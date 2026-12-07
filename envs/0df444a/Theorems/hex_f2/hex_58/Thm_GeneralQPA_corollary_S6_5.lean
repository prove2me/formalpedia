-- Prove2me | Theorems.hex_f2.hex_58.Thm_GeneralQPA_corollary_S6_5
-- name    : GeneralQPA.corollary_S6_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:57.265073+00:00
-- url     : https://prove2.me/theorems/f258b1f2-9e72-5a01-b106-bb2c64f319cd
-- title:
--   Corollary S6.5 — overhang removal is exactly one-site optimal for depolarized inputs
-- statement:
--   Let $0<\eta<1$ and consider the depolarized spectrum $p=(1-\eta\frac{d-1}d,\frac\eta d,\dots,\frac\eta d)$ with target $k=1$. For every $[\varsigma]\vdash_d n$, every $m\ge1$ and every valid environment $[\lambda]$ ($c^{[m][\lambda]}_{[\varsigma]}\ge1$), with $[\mu]$ the overhang removal environment,
--
--   $$ {}^1f^{[\varsigma][m]}_{[\mu],\mathrm{one}}\ge{}^1f^{[\varsigma][m]}_{[\lambda],\mathrm{one}},$$
--
--   with equality only if $[\lambda]=[\mu]$. Hence the overhang-removal protocol is exactly optimal for the one-site utility of depolarized inputs, for all $n$, $m$ and $d$.
--
--   Differences from the source:
--   - encoding: k = 1 → Lean index 0; reason: 0-based
--   - encoding: d ≥ 1 implicit → hypothesis 1 ≤ d; reason: the target must exist
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Corollary S6.5, p. 72 (PDF 88)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Corollary S6.5 (Optimal QPA for depolarizing noise and `1L_one`), PDF 88. For the depolarized
spectrum `p = (1 − η(d−1)/d, η/d, …, η/d)`, `0 < η < 1`, every `[ς] ⊢_d n`, `m ≥ 1`, every valid
environment `[λ]` and `[µ]` the overhang removal rule with `k = 1`:
`1f^{[ς] [m]}_{[µ], one} ≥ 1f^{[ς] [m]}_{[λ], one}` (Eq. (S542)), with equality only if `[λ] = [µ]`. -/
theorem corollary_S6_5 {d n : ℕ} (hd : 1 ≤ d) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (ς : YD d)
    (hς : IsPartitionOf n ς) (m : ℕ) (hm : 1 ≤ m) (lam : YD d) (hlam : IsValidEnv ς lam m) :
    let p : Fin d → ℝ := fun i => if i.val = 0 then 1 - η * ((d : ℝ) - 1) / d else η / d
    let k0 : Fin d := ⟨0, by omega⟩
    sectorUtilityOne ς lam m k0 p ≤ sectorUtilityOne ς (overhangRemoval ς k0 m) m k0 p ∧
      (sectorUtilityOne ς lam m k0 p = sectorUtilityOne ς (overhangRemoval ς k0 m) m k0 p →
        lam = overhangRemoval ς k0 m) := by sorry

end GeneralQPA
