-- Prove2me | Theorems.hex_fd.hex_de.Thm_Formalism_L2_Col_Chars_ofHecke_ok
-- name    : Formalism.L2.Col.Chars.ofHecke_ok
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:55.294759+00:00
-- url     : https://prove2.me/theorems/fddec28e-516a-5ace-a21c-85373f5bc732
-- title:
--   Chars: of Hecke ok
-- statement:
--   The Chars construction uses the of Hecke ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CyclotomicIsCyclotomicExtension.lean#L634-L636
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CyclotomicIsCyclotomicExtension.lean#L634-L636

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

theorem Formalism.L2.Col.Chars.ofHecke_ok {Ch : Chars X Pr R.m} (h : Ch.Ok) (σ₀ : X.K →+* ℂ) (mu : Fin R.m → HChar X.E) (eta : HChar X.E) :
    (Ch.ofHecke σ₀ mu eta).Ok := by sorry
