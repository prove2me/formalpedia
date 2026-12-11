-- Prove2me | Theorems.hex_eb.hex_bd.Thm_GlobalTheory_T_columnPrimeToBasePrime_preserves_common_place
-- name    : GlobalTheory.T.columnPrimeToBasePrime_preserves_common_place
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T17:02:31.110106+00:00
-- url     : https://prove2.me/theorems/ebbdd254-1a72-56a2-ae77-fe4460c0a482
-- title:
--   T: column Prime To Base Prime preserves common place
-- statement:
--   The T construction uses the column Prime To Base Prime preserves common place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnPrimeToBasePrimePreservesCommonPlaceStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnPrimeToBasePrimePreservesCommonPlaceStatement.lean#L8-L9

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnPrimeToBasePrimePreservesCommonPlace
import Mathlib
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_28.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnPrimeToBasePrimePreservesCommonPlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TwU
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.columnPrimeToBasePrime_preserves_common_place : ∀ (D : D7) (X : Fields) (s : Seam D X), s.Ok → X.Ok → ∀ P Q : HeightOneSpectrum (𝓞 X.E), P.under (𝓞 X.F) = Q.under (𝓞 X.F) → (seamP s P).under (𝓞 D.host.F) = (seamP s Q).under (𝓞 D.host.F) := by sorry
