-- Prove2me | Theorems.hex_ea.hex_00.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eval_Gxz_7693103a503d
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_eval_Gxz_7693103a503d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:57:54.938527+00:00
-- url     : https://prove2.me/theorems/ea00bd10-45ca-5dba-9fb1-facd3c4c7e96
-- title:
--   P2 M Formalism Basic Notions Examples  NZ eval Gxz 7693103a503d: P2 M Formalism Basic Notions Examples  NZ eval Gxz 7693103a503d
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ eval Gxz 7693103a503d construction uses the P2 M Formalism Basic Notions Examples  NZ eval Gxz 7693103a503d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowV.lean#L133-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowV.lean#L133-L150

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_56.hex_61.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowV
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
open Formalism.BasicNotions MvPolynomial
variable {Lt : Type} (N0 N1 : ℕ) (l : ℕ) [Fact l.Prime]
variable [Fintype Lt] [DecidableEq Lt]
open Classical

theorem P2M_Formalism_BasicNotions_Examples__NZ_eval_Gxz_7693103a503d (nu : Lt → YoungDiagram) (hnu : ∀ s c, (nu s).colLen c ≤ N0) (I : KM.ColChoice N1 nu) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ_[l]) (Sum.elim (xS N0 l) (zS N0 N1 l)) (KM.Gxz N0 N1 nu I) =
      ∏ s, ∏ c : Fin ((nu s).rowLen 0), if ∀ k, (I s c k : ℕ) = k then 1 else 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«eval_Gxz» := P2M_Formalism_BasicNotions_Examples__NZ_eval_Gxz_7693103a503d
