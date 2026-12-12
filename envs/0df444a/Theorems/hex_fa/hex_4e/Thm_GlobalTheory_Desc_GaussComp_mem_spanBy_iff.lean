-- Prove2me | Theorems.hex_fa.hex_4e.Thm_GlobalTheory_Desc_GaussComp_mem_spanBy_iff
-- name    : GlobalTheory.Desc.GaussComp.mem_spanBy_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:55:59.518368+00:00
-- url     : https://prove2.me/theorems/fa4ec354-1e0e-5c96-91a4-9ee98b9d4ae1
-- title:
--   Gauss Comp: mem span By iff
-- statement:
--   The Gauss Comp construction uses the mem span By iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAtCompAlg.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAtCompAlg.lean#L30-L38

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_68.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageRegSet
import Definitions.hex_bf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAtCompAlg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option autoImplicit false
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.GaussComp

theorem GlobalTheory.Desc.GaussComp.mem_spanBy_iff {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (S : Set F) (v : F) :
    v ∈ spanBy (algebraMap R F) S ↔ v ∈ Submodule.span R S := by sorry
