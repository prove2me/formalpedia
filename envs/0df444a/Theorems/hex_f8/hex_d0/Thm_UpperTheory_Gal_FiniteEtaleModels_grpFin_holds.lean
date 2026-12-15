-- Prove2me | Theorems.hex_f8.hex_d0.Thm_UpperTheory_Gal_FiniteEtaleModels_grpFin_holds
-- name    : UpperTheory.Gal.FiniteEtaleModels.grpFin_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:39:42.765729+00:00
-- url     : https://prove2.me/theorems/f8d0f610-6633-5e46-825e-02faee735f0b
-- title:
--   Finite Etale Models: grp Fin holds
-- statement:
--   The Finite Etale Models construction uses the grp Fin holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/PGrpFin.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/PGrpFin.lean#L26-L33

import Mathlib
import Definitions.hex_77.hex_74.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_IsEtIdealOfPlace
import Definitions.hex_ab.hex_36.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_PGrpFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev GlobalTheory.UPel.HT.ES
open UpperTheory.Gal.FiniteEtaleModels

theorem UpperTheory.Gal.FiniteEtaleModels.grpFin_holds :
    GrpFin := by sorry
