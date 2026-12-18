-- Prove2me | Theorems.hex_e9.hex_3c.Thm_GlobalTheory_GroupBplus_Aff_natFn_eq_of_eq_on
-- name    : GlobalTheory.GroupBplus.Aff.natFn_eq_of_eq_on
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:34:54.72018+00:00
-- url     : https://prove2.me/theorems/e93ce235-a983-53f8-9f80-afbb8f0e5bb1
-- title:
--   Aff: nat Fn eq of eq on
-- statement:
--   The Aff construction uses the nat Fn eq of eq on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionOrderHopfIso.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionOrderHopfIso.lean#L16-L23

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_a2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPairingFunctorialStatement
import Definitions.hex_a8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOrderHopfIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff

theorem GlobalTheory.GroupBplus.Aff.natFn_eq_of_eq_on {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (K : Type) [Field K]
    [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
    {N : ℕ} (hG : IsSemiAbelian G) (hN : N ≠ 0)
    (σ τ : ∀ (B : Type) [CommRing B] [Algebra R B], Tors G N B → B) (hσ : IsNatFn G N σ) (hτ : IsNatFn G N τ)
    (h : ∀ x, σ K x = τ K x) (B : Type) [CommRing B] [Algebra R B] (x : Tors G N B) : σ B x = τ B x := by sorry
