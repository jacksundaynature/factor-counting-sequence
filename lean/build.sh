#!/bin/sh
# Build the FactorCounting library module by module with `lake env lean` (one Lean process at a time).
# Run from this directory after `lake exe cache get` (downloads the Mathlib build for the pinned revision).
# Usage: ./build.sh [Module ...]   (default: all modules in dependency order)
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
OUT="${OUT:-$HERE/.build}"
MODS=${*:-"Basic Dichotomy NotH2 Audit Barrier OMAStmt Bridge Runs Chain Gen GenCounter ProjS ProjSmooth ClassS ClassA Multiplicity TheoremA MainOfF ClassA2 ClassE Counter NT/SmallDivisor WindowCounter WeightedSum ClassF ClassFCore Distinct SmallMass TheoremF DivisorBound Final NT/Rankin NT/ChebyshevSum NT/Density NT/DensityWindow NT/ExplicitPoly NT/Growth NT/FinalDensity ClassFinal ProjSRenewal ClassCor ClassAllAppear ClassProjSet Conditional Density NT/Sizes FinalL MainTheorem DensityThree DensityAll NT/BrunSieve NT/BrunUpper Localised EffDensity EffWindow Effective EffectiveQP EffectiveQPCor DensityRate DensityZero RW/Gen RW/A RW/A2 RW/E RW/F RW/FCore RW/Final Depth/Main Descents Events Frontier Harmonic Merge/OmegaStmt Merge/OmegaRank Merge/OmegaMain NT/DivisorBound NT/SqfIneq NT/WeightedSum OneOne Sparse ProjSMain Sqf/Enum Sqf/World Sqf/Forbidden Sqf/Rank Sqf/Weight Sqf/OmegaRankin Sqf/Bound Sqf/Main TailMin TailHeavy Structure Tree/Basic Tree/Zigzag Tree/Sweep Tree/AllAppear Tree/NoRecurrence"}
for m in $MODS; do
  echo "== $m"
  if [ "$m" = "OMAStmt" ]; then
    mkdir -p "$OUT/OMAStatements"
    lake env sh -c "LEAN_PATH=$OUT:\$LEAN_PATH lean --root=$HERE -o $OUT/OMAStatements/S_mo_376929.olean $HERE/OMAStatements/S_mo_376929.lean"
  else
    mkdir -p "$OUT/FactorCounting/$(dirname "$m")"
    lake env sh -c "LEAN_PATH=$OUT:\$LEAN_PATH lean --root=$HERE -o $OUT/FactorCounting/$m.olean $HERE/FactorCounting/$m.lean"
  fi
done
