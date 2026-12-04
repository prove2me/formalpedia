-- Prove2me | Theorems.hex_f4.hex_6c.Thm_GlobalTheory_CptBesselPairing_integrable_bigCell_of_cpt
-- name    : GlobalTheory.CptBesselPairing.integrable_bigCell_of_cpt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:06:56.44358+00:00
-- url     : https://prove2.me/theorems/f46cdced-4e03-5074-b4a1-83068f261ea6
-- title:
--   Cpt Bessel Pairing: integrable big Cell of cpt
-- statement:
--   The Cpt Bessel Pairing construction uses the integrable big Cell of cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelModuleFormEqIntegralOfCompactCoeff.lean#L191-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelModuleFormEqIntegralOfCompactCoeff.lean#L191-L206

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Definitions.hex_25.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialExhaustion
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_17.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelModuleFormEqIntegralOfCompactCoeff
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CptBesselPairing
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx2
open scoped ENNReal NNReal Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem GlobalTheory.CptBesselPairing.integrable_bigCell_of_cpt (hP : P5.ThmPActualCpt) (P : M.Par) (D : B.RealPlaceData P.k P.r Wp Wq)
    (X : ActualOps P.k P.r D.z D.z' D.π D.π') (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r D.z D.z' D.π D.π')) P.r)
    (st : Fr.Start (Pr (RadSp P.k P.r D.z D.z' D.π D.π'))) (l0 : ℕ)
    (hD : IsData P D.z D.z' D.π D.π' X μ L st l0) (hl1 : 1 ≤ l0) (hlk : l0 ≤ P.k)
    (F F' : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (hF : KB.CptCoef D F) (hF' : KB.CptCoef D F') :
    Integrable (fun q => (bcWeight P.k P.r (Tz P.k P.r D.z) (Tz P.k P.r D.z') q : ℂ) *
      inner ℂ (B.hsVec (B.JF D F' (B.gq D q))) (B.hsVec (B.JF D F (B.gq D q)))) := by sorry
