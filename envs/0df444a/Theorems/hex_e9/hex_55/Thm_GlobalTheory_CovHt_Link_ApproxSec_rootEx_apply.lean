-- Prove2me | Theorems.hex_e9.hex_55.Thm_GlobalTheory_CovHt_Link_ApproxSec_rootEx_apply
-- name    : GlobalTheory.CovHt.Link.ApproxSec.rootEx_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:22:49.005904+00:00
-- url     : https://prove2.me/theorems/e9553020-1ab0-59e5-9e16-8273645fde54
-- title:
--   Approx Sec: root Ex apply
-- statement:
--   The Approx Sec construction uses the root Ex apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarSectionsCuspidal.lean#L84-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarSectionsCuspidal.lean#L84-L98

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology AlgebraicGeometry
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal TensorProduct
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.ApproxSec
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A}
open Classical

theorem GlobalTheory.CovHt.Link.ApproxSec.rootEx_apply (τ : D.host.E →+* ℂ) (i : ℕ) (z : Letter S.Dw) :
    rootEx S.Dw τ i z = if i < S.Dw.p then (if τ = z.1 ∧ i = z.2 then 1 else 0)
      else -(if conjEmb τ = z.1 ∧ S.Dw.p + S.Dw.q - 1 - i = z.2 then 1 else 0) := by sorry
