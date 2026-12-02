-- Prove2me | Theorems.hex_eb.hex_c7.Thm_PositivityTheory_HtPt_Rd_gr_partial_of
-- name    : PositivityTheory.HtPt.Rd.gr_partial_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:22:18.951452+00:00
-- url     : https://prove2.me/theorems/ebc727ee-1687-57e9-a76a-ce9451230455
-- title:
--   Rd: gr partial of
-- statement:
--   The Rd construction uses the gr partial of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RdFlag.lean#L45-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RdFlag.lean#L45-L61

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_65.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdChain
import Definitions.hex_ae.hex_23.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdFlag
import Theorems.hex_1d.hex_24.Thm_GlobalTheory_CompanionTheory_Relay_stable_hopf_order_fundamental_ideal
import Theorems.hex_f3.hex_da.Thm_GlobalTheory_CompanionTheory_Relay_stable_hopf_order_subgroup_characters
import Theorems.hex_8f.hex_02.Thm_GlobalTheory_T_stable_hopf_order_fundamental_ideal
import Theorems.hex_33.hex_43.Thm_GlobalTheory_T_stable_hopf_order_subgroup_characters
import Theorems.hex_e6.hex_f5.Thm_GlobalTheory_T_stable_hopf_order_subgroup_restriction
import Theorems.hex_01.hex_4b.Thm_GlobalTheory_T_stable_hopf_order_subgroup_translation
import Theorems.hex_98.hex_48.Thm_GlobalTheory_T_teichmuller_character_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rd

theorem PositivityTheory.HtPt.Rd.gr_partial_of (hex : type_of% @GlobalTheory.T.teichmuller_character_exists) (hsq : type_of% @GlobalTheory.T.stable_hopf_order_subgroup_restriction)
    (hstep : type_of% @GlobalTheory.T.stable_hopf_order_subgroup_translation) (hsplit : type_of% @GlobalTheory.T.stable_hopf_order_fundamental_ideal)
    (hos : type_of% @GlobalTheory.T.stable_hopf_order_subgroup_characters) : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ (N : Type) [AddCommGroup N] [Module F N] [Fintype N] [DecidableEq N] (AA : HopfOrder (C := C) R N), FStable F AA.carrier → ∀ (n : ℕ) (b : Module.Basis (Fin n) F N), ∀ (χ : MulChar F R) (s : Fin n → NNReal), (∀ i : Fin n, HasLen v R (OmType (stepOrder AA.carrier (flagSub b i) (b i)) χ) (s i)) → HasLen v R (OmType AA.carrier χ) (∏ i, s i) → ∀ j : ℕ, HasLen v R (OmType (AA.carrier.map (LinearMap.funLeft R C (Subtype.val : flagSub b j → N))) χ) (∏ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), s i) := by sorry
