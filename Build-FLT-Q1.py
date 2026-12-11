"""Compile the FLT inputs to MO404462 Q1 against the problem's pinned Mathlib."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

FLT = "6e837e75355538c7f80bab5b956861e86c4eacc2"
FORMAL_CONJECTURES = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ROOTS = (
    "Theorems.Thm_NumberField_exists_completedDedekindZeta_package",
    "Theorems.Thm_NumberField_exists_hadamard_logDeriv_expansion_of_completedZeta_package",
    "Theorems.Thm_Complex_hasSum_one_div_add_one_sub_one_div_add_eq_digamma_add_eulerMascheroniConstant",
    "Theorems.Thm_LanglandsTunnell_HeckeTate_isNicePinned_heckeDatum",
    "Theorems.Thm_NumberField_exists_artinSymbol_principalUnit_eq_prod_of_isConj",
    "Theorems.Thm_NumberField_exists_ne_zero_and_sub_one_mem_and_lt_zero_iff",
    "Definitions.Def_ArtinL_Abelian",
    "Theorems.Thm_LanglandsTunnell_TateLocal_stdRootNumberAt_mul_of_hasConductorExponentAt_zero",
    "Theorems.Thm_LanglandsTunnell_TateLocal_stdRootNumberAt_one",
    "Theorems.Thm_LanglandsTunnell_TateLocal_psiLocal_ne_one",
    "Theorems.Thm_LanglandsTunnell_TateLocal_addCharLevel_psiLocal_eq_count_differentIdeal",
)
FLAGS = ("-j1", "-DmaxHeartbeats=4000000", "-DsynthInstance.maxHeartbeats=400000",
         "-Dbackward.isDefEq.respectTransparency.types=false")
IMPORT = re.compile(r"(?m)^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], encoding="utf-8")


def blob_hash(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def file_path(path):
    if os.name == "nt":
        absolute = str(path.resolve())
        if absolute.startswith("\\\\?\\"):
            return Path(absolute)
        if absolute.startswith("\\\\"):
            return Path("\\\\?\\UNC\\" + absolute[2:])
        return Path("\\\\?\\" + absolute)
    return path


def checked_modules(source, repository):
    tree = git(repository, "ls-tree", "-r", FLT, "--", "Definitions", "Theorems", "P2M")
    hashes = {}
    for line in tree.splitlines():
        metadata, path = line.split("\t", 1)
        hashes[path] = metadata.split()[2]
    ordered = {}
    visiting = set()

    def visit(module):
        if module in ordered:
            return
        if module in visiting:
            raise ValueError(f"Cyclic import at {module}")
        visiting.add(module)
        relative = Path(*module.split(".")).with_suffix(".lean")
        data = file_path(source / relative).read_bytes()
        if blob_hash(data) != hashes.get(relative.as_posix()):
            if blob_hash(data.replace(b"\r\n", b"\n")) != hashes.get(relative.as_posix()):
                raise ValueError(f"Source differs from pinned FLT tree: {relative}")
        for line in IMPORT.findall(data.decode("utf-8-sig")):
            for dep in line.split("--", 1)[0].split():
                if dep.startswith(("Definitions.", "Theorems.", "P2M.")):
                    visit(dep)
        visiting.remove(module)
        ordered[module] = relative

    for root in ROOTS:
        visit(root)
    return ordered


def compile_modules(modules, source, output, packages, lean):
    output.mkdir(parents=True, exist_ok=True)
    stamp = output / "mo404462-toolchain.json"
    pins = {"flt": FLT, "formal-conjectures": FORMAL_CONJECTURES, "mathlib": MATHLIB,
            "lean": subprocess.check_output([lean, "--version"], encoding="utf-8").strip(),
            "flags": list(FLAGS)}
    if "version 4.33.1," not in pins["lean"]:
        raise ValueError(f"Expected Lean 4.33.1, found {pins['lean']}")
    if stamp.exists():
        if json.loads(stamp.read_text(encoding="utf-8")) != pins:
            raise ValueError(f"Toolchain mismatch in {output}. Select a fresh object directory.")
    elif any(output.rglob("*.olean")):
        raise ValueError(f"Objects without a provenance record in {output}. Select a fresh directory.")
    else:
        stamp.write_text(json.dumps(pins, indent=2), encoding="utf-8")
    libs = [p / ".lake/build/lib/lean" for p in packages.iterdir() if p.is_dir()]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [output, *libs]))}
    with tempfile.TemporaryDirectory(dir=output) as stage:
        for index, (module, relative) in enumerate(modules.items(), 1):
            target = file_path(output / relative.with_suffix(".olean"))
            if target.is_file():
                continue
            print(f"[{index}/{len(modules)}] {module}", flush=True)
            temp = file_path(Path(stage) / relative.with_suffix(".olean"))
            temp.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run([lean, *FLAGS, "-o", str(temp), str(relative)], env=env, cwd=source, check=True)
            target.parent.mkdir(parents=True, exist_ok=True)
            for side in temp.parent.glob(temp.name + ".*"):
                os.replace(side, target.with_name(side.name))
            os.replace(temp, target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="checkout of the pinned FLT sources")
    parser.add_argument("formal_conjectures", type=Path, help="problem checkout with its Mathlib cache")
    parser.add_argument("objects", type=Path, help="new or previously created object directory")
    parser.add_argument("--git-tree", type=Path, help="FLT git checkout if source is a separate extracted tree")
    parser.add_argument("--check-only", action="store_true", help="verify pins and the full source closure")
    opts = parser.parse_args()
    source = opts.source.resolve()
    formal = opts.formal_conjectures.resolve()
    packages = formal / ".lake/packages"
    for path, pin in [(formal, FORMAL_CONJECTURES), (packages / "mathlib", MATHLIB)]:
        if git(path, "rev-parse", "HEAD").strip() != pin:
            raise ValueError(f"Expected commit {pin} in {path}")
    modules = checked_modules(source, opts.git_tree or source)
    print(f"Verified {len(modules)} upstream sources against FLT {FLT} for Mathlib {MATHLIB}.", flush=True)
    if not opts.check_only:
        lean = subprocess.check_output(["elan", "which", "lean"], cwd=formal, encoding="utf-8").strip()
        compile_modules(modules, source, opts.objects.resolve(), packages, lean)


if __name__ == "__main__":
    main()
