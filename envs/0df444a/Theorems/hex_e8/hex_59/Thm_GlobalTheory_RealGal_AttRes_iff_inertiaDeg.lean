-- Prove2me | Theorems.hex_e8.hex_59.Thm_GlobalTheory_RealGal_AttRes_iff_inertiaDeg
-- name    : GlobalTheory.RealGal.AttRes.iff_inertiaDeg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:44:19.556306+00:00
-- url     : https://prove2.me/theorems/e85918b4-1b29-5ff4-b3cc-2ca75841b41a
-- title:
--   Att Res: iff inertia Deg
-- statement:
--   The Att Res construction uses the iff inertia Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/RealGaloisRepresentations/IwahoriSphericalTransfer/FinrankAdjoinSqrtNegOne.lean#L104-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/RealGaloisRepresentations/IwahoriSphericalTransfer/FinrankAdjoinSqrtNegOne.lean#L104-L113

import Mathlib
import Definitions.hex_6f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcDefs
import Definitions.hex_bd.hex_0e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_FinrankAdjoinSqrtNegOne
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published UpperTheory.V.Af.Bc
open GlobalTheory GlobalTheory.RealGal
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable {L : Type} [Field L] [NumberField L] [Algebra F L]
omit [Algebra F Ω]

theorem GlobalTheory.RealGal.AttRes.iff_inertiaDeg [IsTotallyReal F] [Algebra L Ω] {l : ℕ} [Fact l.Prime] {a : ℕ} (π : TR.CuspSub F a)
    (ι : Qbar l ≃+* ℂ) (r : G L Ω →* GL (Fin a) (Qbar l)) :
    AttRes π ι L r ↔ ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite, ∃ B, π.HasSat (w.under (𝓞 F)) B ∧
      FrobEig ι r w ((algSat a (normV (w.under (𝓞 F))) B).map (· ^ w.asIdeal.inertiaDeg (𝓞 F))) := by sorry
