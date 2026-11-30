-- Prove2me | Theorems.hex_e0.hex_18.Thm_GlobalTheory_HeckeSplitRow_heckeCharEqOfSplit_of_tie
-- name    : GlobalTheory.HeckeSplitRow.heckeCharEqOfSplit_of_tie
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:02:48.469491+00:00
-- url     : https://prove2.me/theorems/e018649c-b45a-509c-ad35-57b318af4562
-- title:
--   Hecke Split Row: hecke Char Eq Of Split of tie
-- statement:
--   The Hecke Split Row construction uses the hecke Char Eq Of Split of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharEqOfSplitOfTied.lean#L59-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharEqOfSplitOfTied.lean#L59-L73

import Mathlib
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_52.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AgreementAtAlmostAllSplitPrimes
import Definitions.hex_19.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharCmEqOneOfTrivialDegreeOneStatement
import Definitions.hex_21.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EventuallyResidueDegreeOnePrimeMovedByGaloisStatement
import Definitions.hex_d7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharEqOfSplitOfTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitRow
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host

theorem GlobalTheory.HeckeSplitRow.heckeCharEqOfSplit_of_tie : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂)
    (A : NAut N), HeckeCharTie N A → GlobalTheory.IndefiniteRowSideFullHecke.AgreementAtAlmostAllSplitPrimes.HeckeCharEqOfSplit N A := by sorry
