-- Prove2me | Theorems.hex_fb.hex_d4.Thm_Formalism_L2_Pj_frBor_trans
-- name    : Formalism.L2.Pj.frBor_trans
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:30:15.115414+00:00
-- url     : https://prove2.me/theorems/fbd4923d-b808-50d6-8979-133b10ff9c5d
-- title:
--   Pj: fr Bor trans
-- statement:
--   The Pj construction uses the fr Bor trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/UnifGen.lean#L60-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/UnifGen.lean#L60-L83

import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem Formalism.L2.Pj.frBor_trans (hT : TanLin Xo) {S : Type} [CommRing S] [Algebra c.F S] {y y' y'' : FrPt Xo c S}
    {t1 t2 : Ix Dw → Sˣ} (h1 : FrBor t1 y y') (h2 : FrBor t2 y' y'') : ∃ t : Ix Dw → Sˣ, FrBor t y y'' := by sorry
