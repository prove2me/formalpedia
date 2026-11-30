-- Prove2me | Theorems.hex_eb.hex_7c.Thm_Auto_aux_singlyCancellativeAProduct_normalize
-- name    : Auto.aux_singlyCancellativeAProduct_normalize
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:38.295842+00:00
-- url     : https://prove2.me/theorems/eb7cb760-499e-5d8f-8167-4d44aaca7334
-- title:
--   Auto: aux singly Cancellative AProduct normalize
-- statement:
--   Auxiliary finite-index normalization for Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  It is used by
--   `aux_singlyCancellativeA2_sourceCorner_eq_AProduct` in the proof of
--   `aux_memLp_singlyCancellativeCSRawA_of_integrable_source`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5450-L5477
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5450-L5477

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_singlyCancellativeAProduct_normalize (k d : ℕ) (hk : 1 ≤ k)
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ)
    (y : RealVector k × RealVector k) (r : ℝ) (x : RealVector (d + 1)) :
    aux_singlyCancellativeAProduct (k + 1 + d) k hk (by omega) F y r
      (aux_oldPrismTail k d x) =
      ∏ h : Fin k → Fin 2, ∏ i : Fin (d + 1),
        F (prismIndex hk (by omega) (Fin.cast (by omega) i.succ))
          (prismPoint (n := k + 1 + d) (k := k) hk (by omega) y
            (Fin.cons r (aux_oldPrismTail k d x)) h
            (Fin.cast (by omega) i.succ)) := by sorry
