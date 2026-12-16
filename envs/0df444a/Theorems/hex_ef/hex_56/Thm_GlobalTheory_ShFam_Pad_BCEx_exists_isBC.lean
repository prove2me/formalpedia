-- Prove2me | Theorems.hex_ef.hex_56.Thm_GlobalTheory_ShFam_Pad_BCEx_exists_isBC
-- name    : GlobalTheory.ShFam.Pad.BCEx.exists_isBC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:28:23.934171+00:00
-- url     : https://prove2.me/theorems/ef5636de-ca06-5a2f-857e-83a36aee06d1
-- title:
--   BCEx: exists is BC
-- statement:
--   The BCEx construction uses the exists is BC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsLocalization.lean#L183-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsLocalization.lean#L183-L200

import Mathlib
import Definitions.hex_5c.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ScaledTwistingSheafSpec
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPullbackOfNormalFlatProj
import Definitions.hex_07.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemBasesNonempty
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_9b.hex_69.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ExistsGoodLevel
import Definitions.hex_9c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocalization
import Theorems.hex_2f.hex_94.Thm_GlobalTheory_ArcPull_exists_isBC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.BCEx
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {p : ℕ} {W : ValuationSubring ℂ}

theorem GlobalTheory.ShFam.Pad.BCEx.exists_isBC {Xo : ∀ l : Level H, Moduli Dw l} {Y : LocFam Xo} {l : Level H} {c : Coeff l}
    {hg : ∀ p : ℕ, p.Prime → l.GoodAt p} (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (Z : Code Y c hg)
    (Z₀ : Mdl (Y p W hp hW) ⟨l, c, hg p hp⟩) (hi : Z₀.i = ⟨l, c, hg p hp⟩) [IsIso Z₀.π] (hty : ∀ σ, Z₀.ty σ = ∅) :
    ∃ Z', Z.IsBC (hp := hp) (hW := hW) Z' := by sorry
