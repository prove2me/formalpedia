-- Prove2me | Theorems.hex_fb.hex_87.Thm_GlobalTheory_RealMult_LocalGen_exists_basis_away
-- name    : GlobalTheory.RealMult.LocalGen.exists_basis_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:51:58.50348+00:00
-- url     : https://prove2.me/theorems/fb874d87-4e7e-5c97-b419-bd6c50712295
-- title:
--   Local Gen: exists basis away
-- statement:
--   The Local Gen construction uses the exists basis away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantGeneratorLocallyExists.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantGeneratorLocallyExists.lean#L13-L31

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefSpecMap
import Definitions.hex_aa.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantGeneratorLocallyExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.LocalGen

theorem GlobalTheory.RealMult.LocalGen.exists_basis_away {A : Type} [CommRing A] (L : Type) [AddCommGroup L] [Module A L] [Module.Finite A L]
    [Module.Projective A L] (p : PrimeSpectrum A) (n : ℕ) (hn : Module.rankAtStalk (R := A) L p = n) :
    ∃ g : A, g ∉ p.asIdeal ∧ ∀ (B : Type) [CommRing B] [Algebra A B], IsUnit (algebraMap A B g) →
      Nonempty (Module.Basis (Fin n) B (B ⊗[A] L)) := by sorry
