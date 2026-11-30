-- Prove2me | Theorems.hex_ee.hex_dc.Thm_PI_OrbJet_AU_subst_Pm
-- name    : PI.OrbJet.AU.subst_Pm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:48:16.290128+00:00
-- url     : https://prove2.me/theorems/eedc9607-c438-5788-b897-ae913bdb9c03
-- title:
--   AU: subst Pm
-- statement:
--   The AU construction uses the subst Pm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/ConstantCoeffZeroOfBoundGeneral.lean#L80-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/ConstantCoeffZeroOfBoundGeneral.lean#L80-L88

import Definitions.hex_6a.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_UnivEqBiUnion
import Definitions.hex_c7.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ConstantCoeffZeroOfBoundGeneral
import Theorems.hex_32.hex_05.Thm_PI_OrbShared_Tri_IsTri_constantCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries PI.OrbJet PI.OrbJet.OrbW PI.OrbShared PI.OrbJet.OJ
variable (D : D7) (p : ℕ) [Fact p.Prime]

theorem PI.OrbJet.AU.subst_Pm {N0 N1 : ℕ} (ep : ℂ_[p]) (hep : ep ≠ 0) {R : Finset (Pl D)} (hR : IsReps D p R)
    (sg : Pl D → ℂ_[p]) (be : Pl D → MvPowerSeries (ZMod (nP D p)) ℂ_[p])
    (hcc : ∀ r ∈ R, constantCoeff (be r) = 0) (m : Pl D × Fin N0 × Fin N1 →₀ ℕ) :
    subst (fun v : Pl D × Fin N0 × Fin N1 => C ep * logPl D p v) (Pm D p N0 N1 ep R sg be m) =
      monomial m 1 * subst (logPl D p (β := Fin N0 × Fin N1)) (OJ.expS ℂ_[p] (beAll D p R sg be)) := by sorry
