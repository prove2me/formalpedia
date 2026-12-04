-- Prove2me | Theorems.hex_f9.hex_fe.Thm_Formalism_L2_Col_Chars_ofHecke_tied
-- name    : Formalism.L2.Col.Chars.ofHecke_tied
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:16:11.725569+00:00
-- url     : https://prove2.me/theorems/f9fe85b7-73bf-56e3-9285-df9eec72d377
-- title:
--   Chars: of Hecke tied
-- statement:
--   The Chars construction uses the of Hecke tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CyclotomicIsCyclotomicExtension.lean#L661-L679
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CyclotomicIsCyclotomicExtension.lean#L661-L679

import Mathlib
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host Formalism.FrobeniusOrbits
variable {X : Fields} {Pr : Primes X} {R : Ranks}

theorem Formalism.L2.Col.Chars.ofHecke_tied {Ch : Chars X Pr R.m} {W : Wts X Pr.Word R} {σ₀ : X.K →+* ℂ} {mu : Fin R.m → HChar X.E} {eta : HChar X.E}
    (h1 : ∀ j, IsMu0 Ch σ₀ (fun τ => (W.row τ).e j) j (mu j)) (h2 : ∀ j, (mu j).ValuesIn 0 σ₀) (h3 : IsEtaT X σ₀ eta)
    (h4 : eta.ValuesIn (1 / 2) σ₀) : (Ch.ofHecke σ₀ mu eta).Tied σ₀ (fun j τ => (W.row τ).e j) mu eta := by sorry
