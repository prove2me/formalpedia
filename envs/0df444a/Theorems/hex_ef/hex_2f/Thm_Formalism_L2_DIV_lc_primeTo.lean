-- Prove2me | Theorems.hex_ef.hex_2f.Thm_Formalism_L2_DIV_lc_primeTo
-- name    : Formalism.L2.DIV.lc_primeTo
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:24:39.32674+00:00
-- url     : https://prove2.me/theorems/ef2f0444-7493-490f-ad44-4e8aecb29c63
-- title:
--   DIV: lc prime To
-- statement:
--   The DIV construction uses the lc prime To property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean#L142-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean#L142-L163

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]

theorem Formalism.L2.DIV.lc_primeTo (d : 𝓞 K) (hd : d ≠ 0) (w : HeightOneSpectrum (𝓞 K)) :
    ∃ t : 𝓞 K, t ∉ w.asIdeal ∧
      ∀ w' : HeightOneSpectrum (𝓞 K), w' ≠ w → ∃ r : 𝓞 K, r ∉ w'.asIdeal ∧ d ∣ r * t := by sorry
