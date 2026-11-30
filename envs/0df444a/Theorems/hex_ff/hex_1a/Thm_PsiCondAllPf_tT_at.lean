-- Prove2me | Theorems.hex_ff.hex_1a.Thm_PsiCondAllPf_tT_at
-- name    : PsiCondAllPf.tT_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:27:03.561458+00:00
-- url     : https://prove2.me/theorems/ff1a1cde-526d-56fb-aba8-8ba4ae7c7c0e
-- title:
--   Psi Cond All Pf: t T at
-- statement:
--   The Psi Cond All Pf construction uses the t T at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PsiCondAll.lean#L95-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PsiCondAll.lean#L95-L105

import Mathlib
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_d2.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EmbeddingTraceSumAlt_NormUnitsOfCalculation
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.S
open PsiCondAllPf
variable (I : AutInst)

theorem PsiCondAllPf.tT_at (t : I.E ⊗[I.F] Af I.F) (w : HeightOneSpectrum (𝓞 I.F)) :
    (PI.ScPsiExists.UnitaryGroupMassFormula.tT (PI.ScPsiExists.UnitaryGroupMassFormula.tau I.cm.fixed) t) w =
      Formalism.L2.SG.Pf.TypedLoc.trV I w (Formalism.UG.prV (E := I.E) w t) := by sorry
