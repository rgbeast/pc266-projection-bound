#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  "") exec lake env bash check.sh --local ;;
  --local) : ;;
  *) echo "Usage: bash check.sh [--local]" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
out="$tmp/report"
trap 'rm -f "$out" "$tmp/StageA.olean" "$tmp/StageB.olean" "$tmp/StageC.olean" "$tmp/StageD.olean" "$tmp/Physical.olean" "$tmp/Bridges.olean"; rmdir "$tmp"' EXIT
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
lean --version
lean -j1 -o "$tmp/StageA.olean" StageA.lean | tee "$out"
lean -j1 -o "$tmp/StageB.olean" StageB.lean | tee -a "$out"
lean -j1 -o "$tmp/StageC.olean" StageC.lean | tee -a "$out"
lean -j1 -o "$tmp/StageD.olean" StageD.lean | tee -a "$out"
lean -j1 -o "$tmp/Physical.olean" Physical.lean | tee -a "$out"
lean -j1 -o "$tmp/Bridges.olean" Bridges.lean | tee -a "$out"
for module in Variation Reduction Pencil; do
  lean -j1 "$module.lean" | tee -a "$out"
done
if grep -Eq 'sorryAx|declaration uses .sorry.' "$out"; then exit 1; fi
for name in StageA.test_bound StageA.stageA StageA.attained \
  StageB.cubic StageB.stageB StageB.square_dvd StageB.all_cubic StageB.square_strict StageB.mixed StageB.block_sizes \
  StageB.constant_rank StageB.splitting StageB.normal_form StageB.equality_iff \
  StageC.compressed_rigidity StageC.rank_drop StageC.product_span StageC.product_attained \
  StageC.sector StageC.half_sector \
  StageD.pure_ip StageD.pure_outer StageD.maxima StageD.projection_bound StageD.projection_equality \
  StageD.projection_product_span StageD.projection_sector StageD.unit_iff StageD.square_projection_strict \
  line_eq Lines.saturated from_cover pencil_bound rigid; do
  grep -Fqx "'Pencil.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"
done
while read -r name; do
  grep -Fqx "'Pencil.Physical.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"
done < <(awk '/^theorem / {print $2}' Physical.lean)
while read -r name; do
  grep -Fqx "'Pencil.Bridges.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"
done < <(awk '/^theorem / {print $2}' Bridges.lean)
while read -r name; do
  grep -Fqx "'Pencil.Variation.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"
done < <(awk '/^theorem / {print $2}' Variation.lean)
while read -r name; do
  grep -Fqx "'Pencil.Reduction.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"
done < <(awk '/^theorem / {print $2}' Reduction.lean)
