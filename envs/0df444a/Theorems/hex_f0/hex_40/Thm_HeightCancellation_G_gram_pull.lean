-- Prove2me | Theorems.hex_f0.hex_40.Thm_HeightCancellation_G_gram_pull
-- name    : HeightCancellation.G.gram_pull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:28:06.690228+00:00
-- url     : https://prove2.me/theorems/f0405cc7-9be1-57c4-93c9-ef96f52daf09
-- title:
--   G: gram pull
-- statement:
--   The G construction uses the gram pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/ExistsColFrame.lean#L194-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/ExistsColFrame.lean#L194-L225

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_3f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFiniteExtension
import Definitions.hex_24.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFrames
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_06.hex_83.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ExistsColFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HeightCancellation HeightCancellation.G
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SquareStatements.Sing
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω Ω' : Type} [Field Ω] [Field Ω']
  {K K' : Type} [Fintype K] [Fintype K'] {J : K → Type} {J' : K' → Type}
  {x : (Σ k, J k) → Ω} {x' : (Σ k, J' k) → Ω'}

theorem HeightCancellation.G.gram_pull {A : HodgeCpt Y S x} {A' : HodgeCpt Y S x'} {pr : A'.X ⟶ A.X} {i : Ω →+* Ω'} {j : A.Li →+ A'.Li}
    (ho : HodgeOver A' A pr i j) {z : Spec (CommRingCat.of ℂ) ⟶ A'.X} {r : ℕ} {b : Fin r → A.Li}
    {Γ : Matrix (Fin r) (Fin r) ℂ} (hG : A.M.GramAt A.t.PP.L (z ≫ pr) b Γ) :
    A'.M.GramAt A'.t.PP.L z (fun k => j (b k)) Γ := by sorry
