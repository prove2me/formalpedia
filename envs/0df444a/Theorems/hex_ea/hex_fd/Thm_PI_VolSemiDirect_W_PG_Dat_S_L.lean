-- Prove2me | Theorems.hex_ea.hex_fd.Thm_PI_VolSemiDirect_W_PG_Dat_S_L
-- name    : PI.VolSemiDirect.W.PG.Dat.S_L
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:54:45.668178+00:00
-- url     : https://prove2.me/theorems/eafd544c-38c6-5a67-bfb7-68d6c73e28d5
-- title:
--   Dat: S L
-- statement:
--   The Dat construction uses the S L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/HeisenbergCoordinatesMul.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/HeisenbergCoordinatesMul.lean#L13-L18

import Mathlib
import Definitions.hex_c1.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModDefs
import Definitions.hex_cc.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ReflectionFixesNormal
import Definitions.hex_65.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModUni
import Definitions.hex_c5.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModComp
import Definitions.hex_0e.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_HeisenbergCoordinatesMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.PG PI.VolSemiDirect.W.PG.Dat
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ} {D : Dat A n r}

theorem PI.VolSemiDirect.W.PG.Dat.S_L (H : D.Hyp) {S : (n → A) →ₗ[A] (n → A)} (hS : D.FixEZ S) (hf : ∀ a, S (D.f a) = D.f a)
    (hU : D.Uni S) (w : Fin r → n → A) (s : Fin r → Fin r → A) (u : n → A) :
    S (D.L w s u) = D.L (fun a => S (w a)) s (S u) := by sorry
