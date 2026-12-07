-- Prove2me | Theorems.hex_e5.hex_73.Thm_GlobalTheory_UsideLeaf_hermitian_local_global_existence_local_good
-- name    : GlobalTheory.UsideLeaf.hermitian_local_global_existence.local_good
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:16:09.042138+00:00
-- url     : https://prove2.me/theorems/e573c998-039b-50e3-b48e-93dac9f2f8ad
-- title:
--   hermitian local global existence: local good
-- statement:
--   The hermitian local global existence construction uses the local good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLemmas/HermitianLocalGlobalExistence.lean#L87-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLemmas/HermitianLocalGlobalExistence.lean#L87-L192

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_7a.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_LatticeStep
import Definitions.hex_f6.hex_73.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_NormStep
import Definitions.hex_69.hex_84.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_HermitianLocalGlobalExistence
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_35.hex_3a.Thm_GlobalTheory_UTr_IsCyc_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.UsideLeaf GlobalTheory.UsideLeaf.hermitian_local_global_existence

theorem GlobalTheory.UsideLeaf.hermitian_local_global_existence.local_good (E : Type) [Field E] [NumberField E] [IsCMField E] (hU : Unr E) (n : ℕ) (γ₀ : GL (Fin n) E)
    (H₀ : Matrix (Fin n) (Fin n) E) (hH₀ : IsHerm (IsCMField.complexConj E).toRingEquiv.toRingHom H₀)
    (hd : H₀.det ≠ 0)
    (hγH : cT (IsCMField.complexConj E).toRingEquiv.toRingHom γ₀.val * H₀ * γ₀.val = H₀)
    (A B : E[X]) (hAB : A * γ₀.val.charpoly + B * derivative γ₀.val.charpoly = 1)
    (w : Pl E) (hw : ¬ IsSplitAt w)
    (h1 : ∀ i j, algebraMap E (w.adicCompletion E) (γ₀.val i j) ∈ w.adicCompletionIntegers E)
    (h2 : ∀ i j, algebraMap E (w.adicCompletion E) ((γ₀⁻¹ : GL (Fin n) E).val i j) ∈ w.adicCompletionIntegers E)
    (h3 : ∀ i j, algebraMap E (w.adicCompletion E) (H₀ i j) ∈ w.adicCompletionIntegers E)
    (h4 : ∀ i j, algebraMap E (w.adicCompletion E) (H₀⁻¹ i j) ∈ w.adicCompletionIntegers E)
    (h5 : ∀ i, algebraMap E (w.adicCompletion E) (A.coeff i) ∈ w.adicCompletionIntegers E)
    (h6 : ∀ i, algebraMap E (w.adicCompletion E) (B.coeff i) ∈ w.adicCompletionIntegers E)
    (Hw : Matrix (Fin n) (Fin n) (w.adicCompletion E))
    (hHw : IsHerm (cj w) Hw ∧ Hw.det ≠ 0 ∧ cT (cj w) (γ₀.val.map (algebraMap E (w.adicCompletion E))) * Hw *
      γ₀.val.map (algebraMap E (w.adicCompletion E)) = Hw)
    (k m : GL (Fin n) (w.adicCompletion E))
    (hk : k⁻¹ * GeneralLinearGroup.map (algebraMap E (w.adicCompletion E)) γ₀ * k ∈ GlobalTheory.LFun.KGL w n)
    (hm : m ∈ GlobalTheory.LFun.KGL w n) (hkm : m.val = cT (cj w) k.val * Hw * k.val) :
    ∃ c : GL (Fin n) (w.adicCompletion E), c.val * γ₀.val.map (algebraMap E (w.adicCompletion E)) =
      γ₀.val.map (algebraMap E (w.adicCompletion E)) * c.val ∧
      Hw = cT (cj w) c.val * H₀.map (algebraMap E (w.adicCompletion E)) * c.val := by sorry
