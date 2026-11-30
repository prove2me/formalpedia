-- Prove2me | Theorems.hex_ee.hex_be.Thm_MassDataIdxRes_val_natCast_of
-- name    : MassDataIdxRes.val_natCast_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:51:55.965235+00:00
-- url     : https://prove2.me/theorems/eebe5cef-c1cf-5d8a-b5f2-e6c16534fbdf
-- title:
--   Mass Data Idx Res: val nat Cast of
-- statement:
--   The Mass Data Idx Res construction uses the val nat Cast of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ValNatCastOf.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ValNatCastOf.lean#L13-L33

import Mathlib
import Definitions.hex_da.hex_a0.Def_ReciprocityTheory_ResidueCardinality_ArtinOntoB
import Definitions.hex_c9.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfSplit
import Definitions.hex_2f.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ValNatCastOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxRes
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem MassDataIdxRes.val_natCast_of (g : ℕ) (hg1 : (g : 𝓞 F) ∈ v.asIdeal) (hg2 : (g : 𝓞 F) ∉ v.asIdeal ^ 2) :
    Valued.v (((g : v.adicCompletionIntegers F) : v.adicCompletion F)) = WithZero.exp (-1 : ℤ) := by sorry
