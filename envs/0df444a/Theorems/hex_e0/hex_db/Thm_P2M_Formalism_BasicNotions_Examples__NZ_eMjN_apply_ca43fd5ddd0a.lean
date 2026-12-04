-- Prove2me | Theorems.hex_e0.hex_db.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eMjN_apply_ca43fd5ddd0a
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_eMjN_apply_ca43fd5ddd0a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:09:40.734429+00:00
-- url     : https://prove2.me/theorems/e0db0368-9c80-54bf-b8ec-967c30bdccce
-- title:
--   P2 M Formalism Basic Notions Examples  NZ e Mj N apply ca43fd5ddd0a: P2 M Formalism Basic Notions Examples  NZ e Mj N apply ca43fd5ddd0a
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ e Mj N apply ca43fd5ddd0a construction uses the P2 M Formalism Basic Notions Examples  NZ e Mj N apply ca43fd5ddd0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EMjNApply.lean#L34-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EMjNApply.lean#L34-L34

import Definitions.hex_9a.hex_36.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldCondition
import Definitions.hex_55.hex_9d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EMjNApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.Inhab
open scoped TensorProduct
variable (D : D7) [hL : IsEmpty D.nd.Loc] (C : TwCore D.R D.host D.what₂ D.LL0 D.nd) (I : NzIn C)
  (he : ∀ g : G0g D.nd, D.what₂.embLL ((I.eL g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
  (E : EmbC D C)
variable (M : HLat D.what₂.LL) (w : D.what₂.places.Pl) (j : ℕ) (eI : I.ix j → M.ι)

theorem P2M_Formalism_BasicNotions_Examples__NZ_eMjN_apply_ca43fd5ddd0a (x : M.V) : eMjN D C I E M w j eI x = vE D C I E w j (crd D C I E M w j eI x) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«eMjN_apply» := P2M_Formalism_BasicNotions_Examples__NZ_eMjN_apply_ca43fd5ddd0a
