-- Prove2me | Theorems.hex_eb.hex_f4.Thm_Formalism_L2_Col_nz_root_one
-- name    : Formalism.L2.Col.nz_root_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:49:31.482149+00:00
-- url     : https://prove2.me/theorems/ebf4485e-4e6b-5960-92dd-d8fbd42650fe
-- title:
--   Col: nz root one
-- statement:
--   The Col construction uses the nz root one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZa.lean#L142-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZa.lean#L142-L145

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory

theorem Formalism.L2.Col.nz_root_one {X : Fields} (hX : X.Ok) (w : HeightOneSpectrum (𝓞 X.E)) {g : ℕ} (hg : g.Prime)
    (hgw : (g : 𝓞 X.E) ∈ w.asIdeal) (hbig : 2 * X.f + 1 < g) {z : 𝓞 X.E}
    (hz : star ((z : 𝓞 X.E) : X.E) * ((z : 𝓞 X.E) : X.E) = 1) (h1 : z - 1 ∈ w.asIdeal) : z = 1 := by sorry
