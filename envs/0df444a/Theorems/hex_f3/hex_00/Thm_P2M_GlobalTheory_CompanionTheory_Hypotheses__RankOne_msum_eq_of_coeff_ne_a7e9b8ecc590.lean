-- Prove2me | Theorems.hex_f3.hex_00.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_msum_eq_of_coeff_ne_a7e9b8ecc590
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_msum_eq_of_coeff_ne_a7e9b8ecc590
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:17:29.07384+00:00
-- url     : https://prove2.me/theorems/f3007add-3368-5e16-87c5-2f3f59faf1a8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Rank One msum eq of coeff ne a7e9b8ecc590: P2 M Global Theory Companion Theory Hypotheses  Rank One msum eq of coeff ne a7e9b8ecc590
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Rank One msum eq of coeff ne a7e9b8ecc590 construction uses the P2 M Global Theory Companion Theory Hypotheses  Rank One msum eq of coeff ne a7e9b8ecc590 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfClsGLEqSingle.lean#L142-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfClsGLEqSingle.lean#L142-L184

import Mathlib
import Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCuspidalSupportIrreducibleSmoothGL
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_69.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfClsGLEqSingle
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.RankOne
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.JHMult GlobalTheory.LocGL.SupportRing GlobalTheory.LocGL.UnramSupport
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]
open MvPolynomial
variable {Z : ∀ Δ : Segment k, IrrCl (GL (Fin (Δ.len * Δ.d)) k)}
  {Ψ : GrothGL k ≃+ MvPolynomial (Segment k) ℤ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_msum_eq_of_coeff_ne_a7e9b8ecc590 (hG : GeometricLemma) (hBZ : BernsteinZelevinskyFiniteness)
    (hS : IsSegmentClass k Z) (hΨ : IsProductIso k Ψ)
    (hX : ∀ Δ, Ψ (Finsupp.single ⟨Δ.len * Δ.d, Z Δ⟩ 1) = MvPolynomial.X Δ)
    {w : IrrGL k} {s : Multiset (IrrGL k)} (hw : HasSupport w.rep s) {m : Segment k →₀ ℕ}
    (hm : coeff m (Ψ (Finsupp.single w 1)) ≠ 0) : msum m = s := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«RankOne».«msum_eq_of_coeff_ne» := P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_msum_eq_of_coeff_ne_a7e9b8ecc590
