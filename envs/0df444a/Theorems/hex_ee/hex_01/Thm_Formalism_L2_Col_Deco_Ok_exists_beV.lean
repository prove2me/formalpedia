-- Prove2me | Theorems.hex_ee.hex_01.Thm_Formalism_L2_Col_Deco_Ok_exists_beV
-- name    : Formalism.L2.Col.Deco.Ok.exists_beV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:29:31.244098+00:00
-- url     : https://prove2.me/theorems/ee0121d4-30b1-564b-b864-89a09fa2a716
-- title:
--   Ok: exists be V
-- statement:
--   The Ok construction uses the exists be V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsYOfOfMemYbSet.lean#L66-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsYOfOfMemYbSet.lean#L66-L87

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

theorem Formalism.L2.Col.Deco.Ok.exists_beV {d : Deco E n ST SG} (hd : d.Ok) (c : ∀ w : SG, Fin n → 𝓞 E ⧸ w.1.asIdeal) :
    ∃ x ∈ d.N, ∀ w, d.be w x = c w := by sorry
