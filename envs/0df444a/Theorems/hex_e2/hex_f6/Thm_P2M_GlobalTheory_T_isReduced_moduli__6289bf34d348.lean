-- Prove2me | Theorems.hex_e2.hex_f6.Thm_P2M_GlobalTheory_T_isReduced_moduli__6289bf34d348
-- name    : P2M_GlobalTheory_T_isReduced_moduli__6289bf34d348
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:33:11.743036+00:00
-- url     : https://prove2.me/theorems/e2f65164-8184-4c72-933e-9aff8c3145cf
-- title:
--   P2 M Global Theory T is Reduced moduli  6289bf34d348: P2 M Global Theory T is Reduced moduli  6289bf34d348
-- statement:
--   The P2 M Global Theory T is Reduced moduli  6289bf34d348 construction uses the P2 M Global Theory T is Reduced moduli  6289bf34d348 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModuliIsReducedStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModuliIsReducedStatement.lean#L8-L9

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliIsReduced
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_7d.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliIsReducedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isReduced_moduli__6289bf34d348 : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l), IsReduced Xo.X := by sorry

alias «GlobalTheory».«T».«isReduced_moduli'» := P2M_GlobalTheory_T_isReduced_moduli__6289bf34d348
