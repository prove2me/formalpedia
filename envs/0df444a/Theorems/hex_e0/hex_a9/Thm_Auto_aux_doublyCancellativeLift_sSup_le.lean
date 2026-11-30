-- Prove2me | Theorems.hex_e0.hex_a9.Thm_Auto_aux_doublyCancellativeLift_sSup_le
-- name    : Auto.aux_doublyCancellativeLift_sSup_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:05:20.069561+00:00
-- url     : https://prove2.me/theorems/e0a9e164-3ee8-515b-9a38-c9949fc53a57
-- title:
--   Auto: aux doubly Cancellative Lift s Sup le
-- statement:
--   Auxiliary for Proposition `Auto.doublyCauchySchwarzKernel_memW0`,
--    formalized as
--   `cauchySchwarzAtNMinusOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3302-L3342
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3302-L3342

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_doublyCancellativeLift_sSup_le
    (n J : ℕ) (hn : 2 ≤ n) (hJ : 1 ≤ J)
    (rho rhotilde : Fin J → KKernel (n - 1))
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hrhotilde : ∀ j, MemW0 (rhotilde j)) (hphi : ∀ j, MemW0 (phi j))
    (hle : ∀ j u, |rho j u| ≤ |rhotilde j u|)
    (F0 : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF0 : F0 ∈ normalizedFunctionTuples n) :
    sSup (Set.range (fun G : NormalizedFunctionTuple n =>
      |prismBrascampLiebForm n n (by omega) le_rfl
        (doublyCancellativeLift n J (by omega) rho phi) (fun i x => G.1 i x)|)) ≤
      sSup (Set.range (fun G : NormalizedFunctionTuple n =>
        |prismBrascampLiebForm n n (by omega) le_rfl
          (doublyCancellativeLift n J (by omega) rhotilde phi) (fun i x => G.1 i x)|)) := by sorry
