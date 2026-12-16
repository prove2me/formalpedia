-- Prove2me | Theorems.hex_fb.hex_ea.Thm_GlobalTheory_FlatModel_locallyOfFiniteType_of_overIncl
-- name    : GlobalTheory.FlatModel.locallyOfFiniteType_of_overIncl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:55:20.990797+00:00
-- url     : https://prove2.me/theorems/fbeaedd6-f235-5cf6-82e1-90aeb4ecf61f
-- title:
--   Flat Model: locally Of Finite Type of over Incl
-- statement:
--   The Flat Model construction uses the locally Of Finite Type of over Incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelChangeLocallyFiniteType.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelChangeLocallyFiniteType.lean#L24-L31

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_17.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelChangeLocallyFiniteType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompHt GlobalTheory.AllWt
open GlobalTheory GlobalTheory.FlatModel

theorem GlobalTheory.FlatModel.locallyOfFiniteType_of_overIncl : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l l' : Level H} {Xo : Moduli Dw l} {Xo' : Moduli Dw l'} {c : Coeff l} {c' : Coeff l'} (r : Xo'.XF c' ⟶ Xo.XF c) (hle : c.F ≤ c'.F), GlobalTheory.FlatModel.OverIncl r hle → LocallyOfFiniteType r := by sorry
