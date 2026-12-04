-- Prove2me | Theorems.hex_de.hex_82.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_e0F_fb59a23d5bba
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_evS_e0F_fb59a23d5bba
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:05.249539+00:00
-- url     : https://prove2.me/theorems/de821c57-92af-5cc7-9ba1-36bbbbd01c55
-- title:
--   P2 M Formalism Basic Notions Examples  NZ ev S e0 F fb59a23d5bba: P2 M Formalism Basic Notions Examples  NZ ev S e0 F fb59a23d5bba
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ ev S e0 F fb59a23d5bba construction uses the P2 M Formalism Basic Notions Examples  NZ ev S e0 F fb59a23d5bba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeL.lean#L74-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeL.lean#L74-L93

import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
import Definitions.hex_9a.hex_91.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeL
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
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)
variable (K : Type) [Field K] [CharZero K]
variable (Lb : Lbl H) (what₂ : Rows.Data R) (h : NHyp H what₂)
omit [CharZero K]

theorem P2M_Formalism_BasicNotions_Examples__NZ_evS_e0F_fb59a23d5bba {what₂ : Rows.Data R} (N : NData R H what₂)
    (es : ∀ k, (ZMod (H.g k))[X] → MonoidAlgebra K (GL (Fin R.r) (ZMod (H.g k))))
    (ψ : ∀ kv : Ix N, GL (Fin R.r) (ZMod (H.g kv.1)) → K) (f : ∀ k, N.PlG k → (ZMod (H.g k))[X]) (hf : GoodT N f)
    (hδ : ∀ (kv : Ix N) (p : (ZMod (H.g kv.1))[X]), evS (ψ kv) (es kv.1 p) = if p = f kv.1 kv.2 then 1 else 0) :
    evS (fun g : G0g N => ∏ kv, ψ kv (g kv)) (e0F N es) = 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«evS_e0F» := P2M_Formalism_BasicNotions_Examples__NZ_evS_e0F_fb59a23d5bba
