-- Prove2me | Theorems.hex_e6.hex_cc.Thm_PI_SupportDatumW_prodFac_noTop
-- name    : PI.SupportDatumW.prodFac_noTop
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:50:04.032979+00:00
-- url     : https://prove2.me/theorems/e6cc2211-15ec-5425-ab38-07dbad006898
-- title:
--   Support Datum W: prod Fac no Top
-- statement:
--   The Support Datum W construction uses the prod Fac no Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/PowModTwoOfSq.lean#L114-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/PowModTwoOfSq.lean#L114-L127

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_30.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_PowModTwoOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SupportDatumW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.SupportDatumW.prodFac_noTop (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (T T' : ℕ) (p : PlF D)
    (bs : List (D.host.E × ℕ)) (a : ℕ) (ha : 1 ≤ a) (hsz : ∀ b ∈ bs, 1 ≤ b.2)
    (hend : a + (bs.map Prod.snd).sum ≤ D.R.rS + 1) :
    prodFac (gF D δ T T' p) a bs = Hm D δ p a (bs.map Prod.snd).sum := by sorry
