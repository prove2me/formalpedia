-- Prove2me | Theorems.hex_ef.hex_92.Thm_GlobalTheory_Mum_Desc_isExtension_secExt
-- name    : GlobalTheory.Mum.Desc.isExtension_secExt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:39:44.337268+00:00
-- url     : https://prove2.me/theorems/ef92c414-1ebf-5789-ba25-9cc7ac23cf21
-- title:
--   Desc: is Extension sec Ext
-- statement:
--   The Desc construction uses the is Extension sec Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundlePowSectionsAlgClosureFieldBaseChange.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundlePowSectionsAlgClosureFieldBaseChange.lean#L43-L47

import Mathlib
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamExt
import Definitions.hex_42.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundlePowSectionsAlgClosureFieldBaseChange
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
open GlobalTheory.Mum GlobalTheory.Mum.Desc
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Desc

theorem GlobalTheory.Mum.Desc.isExtension_secExt : ∀ (R : Type) [CommRing R] [IsDomain R] (A : PolAV (Sp (FractionRing R))) (F : Type) [Field F] [Algebra (FractionRing R) F] (em : Kb R →ₐ[FractionRing R] F) (N : ℕ), letI : Algebra (Kb R) F := em.toRingHom.toAlgebra; GlobalTheory.FieldBaseChange.IsExtension (secExt A em N) := by sorry
