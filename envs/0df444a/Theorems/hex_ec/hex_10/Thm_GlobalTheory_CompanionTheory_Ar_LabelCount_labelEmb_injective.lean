-- Prove2me | Theorems.hex_ec.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_LabelCount_labelEmb_injective
-- name    : GlobalTheory.CompanionTheory.Ar.LabelCount.labelEmb_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:03:47.76815+00:00
-- url     : https://prove2.me/theorems/ec10ecec-5db4-4658-a08c-38eb7adca034
-- title:
--   Label Count: label Emb injective
-- statement:
--   The Label Count construction uses the label Emb injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FinrankFiniteFlatTorsionSubschemeEqCardPoints.lean#L31-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FinrankFiniteFlatTorsionSubschemeEqCardPoints.lean#L31-L42

import Mathlib
import Definitions.hex_65.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSubFibreSubFib
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_de.hex_78.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ImaginaryRootConj
import Definitions.hex_26.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LabelCount
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H}

theorem GlobalTheory.CompanionTheory.Ar.LabelCount.labelEmb_injective (c : Coeff l) : Function.Injective (labelEmb (H := H) c) := by sorry
