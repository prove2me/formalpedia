-- Prove2me | Theorems.hex_e4.hex_17.Thm_P2M_Formalism_BasicNotions_Examples__NZ_sv_li_89c865d27d4c
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_sv_li_89c865d27d4c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:00:58.842723+00:00
-- url     : https://prove2.me/theorems/e417c911-3a4c-59da-8ce3-03e86205f786
-- title:
--   P2 M Formalism Basic Notions Examples  NZ sv li 89c865d27d4c: P2 M Formalism Basic Notions Examples  NZ sv li 89c865d27d4c
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ sv li 89c865d27d4c construction uses the P2 M Formalism Basic Notions Examples  NZ sv li 89c865d27d4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EMjNApply.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EMjNApply.lean#L68-L69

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
variable (hb : Function.Bijective eI)

theorem P2M_Formalism_BasicNotions_Examples__NZ_sv_li_89c865d27d4c : LinearIndependent (C.Ok (E.twI w) 1) (sv D C I E w j) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«sv_li» := P2M_Formalism_BasicNotions_Examples__NZ_sv_li_89c865d27d4c
