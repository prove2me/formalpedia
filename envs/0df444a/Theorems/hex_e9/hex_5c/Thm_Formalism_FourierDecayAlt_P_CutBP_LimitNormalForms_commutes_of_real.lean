-- Prove2me | Theorems.hex_e9.hex_5c.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_commutes_of_real
-- name    : Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.commutes_of_real
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:18:10.512637+00:00
-- url     : https://prove2.me/theorems/e95cb300-f3fc-5960-9e5a-a664439f869c
-- title:
--   Limit Normal Forms: commutes of real
-- statement:
--   The Limit Normal Forms construction uses the commutes of real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/HatCap.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/HatCap.lean#L42-L55

import Definitions.hex_85.hex_0d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatProd
import Definitions.hex_d3.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatOpRFinal
import Definitions.hex_d9.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatBdd
import Definitions.hex_dd.hex_3b.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatCap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSectionVars false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.FourierDecayAlt.P.CutMP
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}

theorem Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.commutes_of_real {k r : ℕ} (D : B.RealPlaceData k r Wp Wq) (Θ : B.DiffOp k r Wp Wq) (ε : ℂ)
    (G : (B.Mat k r → (Wq →L[ℂ] Wp)) → B.Mat k r → (Wq →L[ℂ] Wp)) (hO : B.opOrder Θ = r + k)
    (hR : ∀ (UU : Set (B.Mat k r)) (F : B.Mat k r → (Wq →L[ℂ] Wp)), B.CkOn ((r + k : ℕ) : ℕ∞) UU F →
      ∀ g ∈ UU, g ∈ B.GV k r → B.opApply Θ F g = ε • G F g)
    (hI : ∀ p : B.SS k r, D.inSS p → ∀ F : B.Mat k r → (Wq →L[ℂ] Wp), B.CkOn ((r + k : ℕ) : ℕ∞) (B.GV k r) F →
      ∀ g ∈ B.GPos D, G (B.rho D p F) g = B.rho D p (G F) g) : B.Commutes D (B.GPos D) Θ := by sorry
