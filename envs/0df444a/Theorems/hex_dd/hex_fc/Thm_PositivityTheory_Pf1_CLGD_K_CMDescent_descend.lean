-- Prove2me | Theorems.hex_dd.hex_fc.Thm_PositivityTheory_Pf1_CLGD_K_CMDescent_descend
-- name    : PositivityTheory.Pf1.CLGD.K.CMDescent.descend
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:16:07.051331+00:00
-- url     : https://prove2.me/theorems/ddfcb6f9-7e98-52bc-b81b-d49644c66018
-- title:
--   CMDescent: descend
-- statement:
--   The CMDescent construction uses the descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CMDescent.lean#L91-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CMDescent.lean#L91-L118

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_16.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMDescent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CMDescent
variable (F : Type*) {E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω]

theorem PositivityTheory.Pf1.CLGD.K.CMDescent.descend [FiniteDimensional F E] (hint : ∀ x : Ω, IsIntegral F x → IsIntegral E x)
    (Y : IntermediateField F Ω) (hYE : ∀ e : E, algebraMap E Ω e ∈ Y)
    (Hp : Subgroup (Ω ≃ₐ[F] Ω)) [Hp.Normal] (hHo : IsOpen (Hp : Set (Ω ≃ₐ[F] Ω)))
    (hHs : Group.IsSolvable ((Ω ≃ₐ[F] Ω) ⧸ Hp)) (hsup : Hp ⊔ Y.fixingSubgroup = ⊤)
    (N : Subgroup (Ω ≃ₐ[E] Ω)) (hN : ∀ σ : Ω ≃ₐ[E] Ω, res F σ ∈ Y.fixingSubgroup → σ ∈ N) :
    IsOpen ((Hp.comap (res F (E := E) (Ω := Ω)) : Subgroup (Ω ≃ₐ[E] Ω)) : Set (Ω ≃ₐ[E] Ω)) ∧
      Group.IsSolvable ((Ω ≃ₐ[E] Ω) ⧸ Hp.comap (res F (E := E) (Ω := Ω))) ∧ Hp.comap (res F (E := E) (Ω := Ω)) ⊔ N = ⊤ := by sorry
