-- Prove2me | Theorems.hex_f6.hex_ea.Thm_GlobalTheory_MinorShiftJet_det_change
-- name    : GlobalTheory.MinorShiftJet.det_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:50:29.750804+00:00
-- url     : https://prove2.me/theorems/f6ea5d68-8907-5971-b697-693a43c0bd31
-- title:
--   Minor Shift Jet: det change
-- statement:
--   The Minor Shift Jet construction uses the det change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/BlockOfNormalForm.lean#L295-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/BlockOfNormalForm.lean#L295-L309

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BlockOfNormalForm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.MinorShiftJet
variable {K : Type} [Field K]
variable {I : Fin 2 → Type} [∀ g, Fintype (I g)]

theorem GlobalTheory.MinorShiftJet.det_change {n : ℕ} (g : Fin 2) (p : Fin n → I g) (A : Fin n → Fin n → K) :
    Matrix.det (Matrix.of fun ρ c : Fin n =>
      (∑ x : I g, MvPolynomial.C (∑ b, A c b * (if x = p b then (1 : K) else 0) : K) *
        MvPolynomial.X (ρ, (⟨g, x⟩ : WV I)) : MvPolynomial (Fin n × WV I) K)) =
      MvPolynomial.C (Matrix.of A).det * letterDet K g p := by sorry
