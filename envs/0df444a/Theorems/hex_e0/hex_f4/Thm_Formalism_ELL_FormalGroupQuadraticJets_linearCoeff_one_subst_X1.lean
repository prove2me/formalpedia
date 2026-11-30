-- Prove2me | Theorems.hex_e0.hex_f4.Thm_Formalism_ELL_FormalGroupQuadraticJets_linearCoeff_one_subst_X1
-- name    : Formalism.ELL.FormalGroupQuadraticJets.linearCoeff_one_subst_X1
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:17:48.422532+00:00
-- url     : https://prove2.me/theorems/e0f41fa0-8112-41d7-b31f-e4c84956e3e9
-- title:
--   Formal Group Quadratic Jets: linear Coeff one subst X1
-- statement:
--   The Formal Group Quadratic Jets construction uses the linear Coeff one subst X1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/JetsTwo.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/JetsTwo.lean#L64-L69

import Definitions.hex_a9.hex_10.Def_Formalism_EllipticTorsion_JetsCube
import Definitions.hex_cd.hex_6c.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ConstantCoeffSubstOfZero
import Definitions.hex_e6.hex_64.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_JetsTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
noncomputable section
open Formalism Formalism.ELL Formalism.ELL.FormalGroupQuadraticJets
open Formalism.G.LogCR
variable {K : Type*} [CommRing K]

theorem Formalism.ELL.FormalGroupQuadraticJets.linearCoeff_one_subst_X1 (g : PowerSeries K) :
    ccd 1 (g.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) K)) =
      PowerSeries.coeff 1 g := by sorry
