-- Prove2me | Theorems.hex_f9.hex_1e.Thm_Formalism_L2_Col_Deco_yOf_eq_of_mem
-- name    : Formalism.L2.Col.Deco.yOf_eq_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:29:45.864554+00:00
-- url     : https://prove2.me/theorems/f91e71c4-86dd-5636-a659-152ad610e48a
-- title:
--   Deco: y Of eq of mem
-- statement:
--   The Deco construction uses the y Of eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsYOfOfMemYbSet.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsYOfOfMemYbSet.lean#L61-L64

import Definitions.hex_6c.hex_81.Def_Formalism_LocalToGlobal_Columns_RefXi1Above
import Definitions.hex_56.hex_43.Def_Formalism_LocalToGlobal_Columns_ExistsYOfOfMemYbSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.Deco.yOf_eq_of_mem {d : Deco E n ST SG} (hl : ∀ w, d.HasLift w) (hq2 : ∀ w : SG, ((qOf w.1 : ℕ) : 𝓞 E) ∉ w.1.asIdeal ^ 2)
    {v : ∀ w : SG, Fin n → 𝓞 E ⧸ w.1.asIdeal} {z : Sp E n} (hz : z ∈ d.yOf v) : d.yOf v = {z' | ∀ w : SG, z' - z ∈ d.at w.1} := by sorry
