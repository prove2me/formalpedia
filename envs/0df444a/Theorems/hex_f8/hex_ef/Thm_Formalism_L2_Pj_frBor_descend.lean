-- Prove2me | Theorems.hex_f8.hex_ef.Thm_Formalism_L2_Pj_frBor_descend
-- name    : Formalism.L2.Pj.frBor_descend
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:23:37.558584+00:00
-- url     : https://prove2.me/theorems/f8ef4481-aca9-5d71-b595-30ab574554bc
-- title:
--   Pj: fr Bor descend
-- statement:
--   The Pj construction uses the fr Bor descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenSpecDesc.lean#L124-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenSpecDesc.lean#L124-L160

import Definitions.hex_07.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecSep
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_62.hex_e8.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecDesc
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem Formalism.L2.Pj.frBor_descend {S T : Type} [CommRing S] [Algebra c.F S] [IsReduced S] [CommRing T] [Algebra c.F T]
    (φ : S →ₐ[c.F] T) (hφ : Function.Injective φ) {y y' : FrPt Xo c S} {z z' : FrPt Xo c T} {t : Ix Dw → Tˣ}
    (hz : FrMap φ y z) (hz' : FrMap φ y' z') (hb : FrBor t z z')
    (hinv : ∀ k, ∃ b : S, φ b = ((t k)⁻¹ : Tˣ)) :
    ∃ tS : Ix Dw → Sˣ, FrBor tS y y' ∧ ∀ k, φ (tS k : S) = t k := by sorry
