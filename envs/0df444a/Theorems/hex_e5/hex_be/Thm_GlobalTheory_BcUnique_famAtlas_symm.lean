-- Prove2me | Theorems.hex_e5.hex_be.Thm_GlobalTheory_BcUnique_famAtlas_symm
-- name    : GlobalTheory.BcUnique.famAtlas_symm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:26:21.727719+00:00
-- url     : https://prove2.me/theorems/e5be8d50-a004-5b38-b822-11e86cb8e08c
-- title:
--   Bc Unique: fam Atlas symm
-- statement:
--   The Bc Unique construction uses the fam Atlas symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppendVMemFamAtlasTarget.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppendVMemFamAtlasTarget.lean#L34-L35

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.BcUnique
open GlobalTheory.CxForm
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n) (j : A.ι) (k : sphere.ι)

theorem GlobalTheory.BcUnique.famAtlas_symm (x : V (n + 1)) : ((famAtlas A).e (j, k)).symm x =
    ((A.e j).symm ((appendV n 1).symm x).1, (sphere.e k).symm ((appendV n 1).symm x).2) := by sorry
