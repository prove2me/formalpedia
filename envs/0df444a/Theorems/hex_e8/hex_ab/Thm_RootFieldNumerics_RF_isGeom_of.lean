-- Prove2me | Theorems.hex_e8.hex_ab.Thm_RootFieldNumerics_RF_isGeom_of
-- name    : RootFieldNumerics.RF.isGeom_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:16:16.072892+00:00
-- url     : https://prove2.me/theorems/e8abdb7d-b652-55dd-a677-db8e96f7f09b
-- title:
--   RF: is Geom of
-- statement:
--   The RF construction uses the is Geom of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SpecMapFactorisation.lean#L51-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SpecMapFactorisation.lean#L51-L74

import Definitions.hex_02.hex_79.Def_Development_WeilBound_CoreStatements_FlagImmersions_FibSandwich
import Definitions.hex_3e.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatTheoremOfParts
import Definitions.hex_ea.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatTheoremOfResolutionGagaStatement
import Definitions.hex_41.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatZeroFromResolutionAndGagaStatement
import Definitions.hex_55.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatFirstFromResolutionAndGagaStatement
import Definitions.hex_8e.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KroneckerCharacterPeriodFormulaStatement
import Definitions.hex_fc.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatGenFrameComplexCompatStatement
import Definitions.hex_6e.hex_69.Def_Development_WeilBound_CoreStatements_FlagImmersions_SpecMapFactorisation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open RootFieldNumerics RootFieldNumerics.RF
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}

theorem RootFieldNumerics.RF.isGeom_of {l : Level H} {Xo : Moduli D l} {c : Coeff l} [NumberField c.F]
    {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {M : Top.RootModel (CMType H) (D.p + D.q)}
    {Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))} {Fx : FixedData Y Sys}
    (o : RootOrigin Y S M Fx) {U : Set (Xo.XF c)} (Z : CptOver Y U)
    (h : genPt o.𝔐.ξ₀ = genPt (Z.ξ₀ ≫ Y.j)) : Z.IsGeom := by sorry
