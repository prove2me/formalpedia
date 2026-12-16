-- Prove2me | Theorems.hex_fc.hex_9c.Thm_GlobalTheory_Mum_unimodLattice_bar_bar
-- name    : GlobalTheory.Mum.unimodLattice_bar_bar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:27:52.26793+00:00
-- url     : https://prove2.me/theorems/fc9c3582-a0d1-587f-9922-6f3856ac6263
-- title:
--   Mum: unimod Lattice bar bar
-- statement:
--   The Mum construction uses the unimod Lattice bar bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnimodLatticeBarBar.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnimodLatticeBarBar.lean#L15-L18

import Mathlib
import Definitions.hex_27.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnimodularPosDefAdjointActionStatement
import Definitions.hex_09.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmFieldTraceFormGramMatrixPosDefStatement
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_94.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodLatticeBarBar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.unimodLattice_bar_bar {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (a : 𝓞 E) :
    H.bar (H.bar a) = a := by sorry
