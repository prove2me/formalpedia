-- Prove2me | Theorems.hex_e6.hex_57.Thm_UpperTheory_Lit_Dz_depthZeroInertiaBig_of_narrowBig
-- name    : UpperTheory.Lit.Dz.depthZeroInertiaBig_of_narrowBig
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:28:56.185063+00:00
-- url     : https://prove2.me/theorems/e657d399-91c4-5bb1-9038-10fed91cd3e6
-- title:
--   Dz: depth Zero Inertia Big of narrow Big
-- statement:
--   The Dz construction uses the depth Zero Inertia Big of narrow Big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/DepthZeroInertiaBigOfNarrowBig.lean#L19-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/DepthZeroInertiaBigOfNarrowBig.lean#L19-L103

import Mathlib
import Definitions.hex_e1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroInertiaOfLanglands
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_b4.hex_3e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzBigDef
import Definitions.hex_66.hex_36.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_DepthZeroInertiaBigOfNarrowBig
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq GlobalTheory.SmGL Formalism.L2.NT
open DiscreteGroups.sglob.DzType
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Dz
open GlobalTheory.DepthZeroBridge
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped Pointwise

theorem UpperTheory.Lit.Dz.depthZeroInertiaBig_of_narrowBig : DiscreteGroups.sglob.DzType.NarrowBig → GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.LocalLanglandsGL →
    DiscreteGroups.sglob.DzType.DepthZeroInertiaBig := by sorry
