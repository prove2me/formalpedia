-- Prove2me | Theorems.hex_ee.hex_cc.Thm_P2M_Formalism_BasicNotions_Examples__TwB_delta_eq_one_02d661e65c53
-- name    : P2M_Formalism_BasicNotions_Examples__TwB_delta_eq_one_02d661e65c53
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:40:29.316582+00:00
-- url     : https://prove2.me/theorems/eecce14c-fa12-4722-b717-5bc487f2f265
-- title:
--   P2 M Formalism Basic Notions Examples  Tw B delta eq one 02d661e65c53: P2 M Formalism Basic Notions Examples  Tw B delta eq one 02d661e65c53
-- statement:
--   The P2 M Formalism Basic Notions Examples  Tw B delta eq one 02d661e65c53 construction uses the P2 M Formalism Basic Notions Examples  Tw B delta eq one 02d661e65c53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocH.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocH.lean#L78-L81

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_0a.hex_e8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc LB
attribute [instance] RcgAt.grpRCG RcgAt.finRCG
open Formalism.BasicNotions.Examples₂.TwB
variable {R : Ranks} (H : Host R) (F : Type) [Field F] [NumberField F]
  {Ω : Type} [Field Ω] [Algebra H.E Ω] {cc : Ω ≃+* Ω}
variable (dg : ∀ l : ℕ, DeltaGap H cc (pOf H l))
variable (l : ℕ) [hl : Fact l.Prime]

theorem P2M_Formalism_BasicNotions_Examples__TwB_delta_eq_one_02d661e65c53 (σ : Formalism.ConjugateSelfDual.G H.E Ω) : delta H F dg l σ = 1 ↔ dOf H dg l σ = 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«TwB».«delta_eq_one» := P2M_Formalism_BasicNotions_Examples__TwB_delta_eq_one_02d661e65c53
