-- Prove2me | Theorems.hex_e7.hex_16.Thm_Formalism_MainNotions_J_nprimeMuR_at
-- name    : Formalism.MainNotions.J.nprimeMuR_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:11:20.173273+00:00
-- url     : https://prove2.me/theorems/e716bd01-6fc3-5bf0-86eb-606dce476b3c
-- title:
--   J: nprime Mu R at
-- statement:
--   The J construction uses the nprime Mu R at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L694-L709
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L694-L709

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.J.nprimeMuR_at (hQD : SizeQD L) (hG : SizeG L) (hdef : DV.NprimeDef D L) (hZ : L.ZeroAbove)
    (hlat : ∀ u, (D.div.Nu u).L.FG ∧ 0 < (D.div.Nu u).rank) (CT CG : ℝ)
    (hT : ∀ u, Real.log ((D.mem u).A.T : ℝ) ≤ CT * L.sc.X'' D.R.n)
    (hC : ∀ u, Real.log ((D.mem u).C.DGam : ℝ) ≤ CG * L.sc.X'' D.R.n) (u : D.what₂.Word) :
    |(D.div.Nu u).mu - (L.NuH u).mu - ∑ w ∈ L.supp, SizeData₂.sz w (L.sg u w)| ≤
      (2 * (Real.log 4 + 3 + CT + CG)) * L.sc.X'' D.R.n := by sorry
