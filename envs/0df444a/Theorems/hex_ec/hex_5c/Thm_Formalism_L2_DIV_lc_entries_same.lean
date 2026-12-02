-- Prove2me | Theorems.hex_ec.hex_5c.Thm_Formalism_L2_DIV_lc_entries_same
-- name    : Formalism.L2.DIV.lc_entries_same
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:44:28.994895+00:00
-- url     : https://prove2.me/theorems/ec5c25ba-f4ff-59ed-8321-7c467197bd8c
-- title:
--   DIV: lc entries same
-- statement:
--   The DIV construction uses the lc entries same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean#L325-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean#L325-L330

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
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem Formalism.L2.DIV.lc_entries_same (w : HeightOneSpectrum (𝓞 K)) {M : Submodule (𝓞 K) (Fin n → K)} {B B' : GL (Fin n) K}
    (hB : IsBasisAt w M B) (hB' : IsBasisAt w M B') (a b : Fin n) :
    ((B'⁻¹ * B : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b ∈
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (1 : Submodule (𝓞 K) K) := by sorry
