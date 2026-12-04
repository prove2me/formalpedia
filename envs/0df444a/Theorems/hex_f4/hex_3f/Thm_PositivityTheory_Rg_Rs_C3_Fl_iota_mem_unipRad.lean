-- Prove2me | Theorems.hex_f4.hex_3f.Thm_PositivityTheory_Rg_Rs_C3_Fl_iota_mem_unipRad
-- name    : PositivityTheory.Rg.Rs.C3.Fl.iota_mem_unipRad
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:47.587284+00:00
-- url     : https://prove2.me/theorems/f43f3205-3168-56df-9542-54f7f14af716
-- title:
--   Fl: iota mem unip Rad
-- statement:
--   The Fl construction uses the iota mem unip Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/AwayPartMulIotaWPart.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/AwayPartMulIotaWPart.lean#L109-L112

import Definitions.hex_67.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_FlDefs
import Definitions.hex_0f.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_AwayPartMulIotaWPart
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.SmGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.C3 PositivityTheory.Rg.Rs.C3.Fl
variable {E : Type} [Field E] [NumberField E]
variable {N : ℕ} {w : HeightOneSpectrum (𝓞 E)}
variable {c : ℕ} {n : Fin c → ℕ} (h : ∑ i, n i = N)

theorem PositivityTheory.Rg.Rs.C3.Fl.iota_mem_unipRad {u : GL (Fin N) (w.adicCompletion E)} (hu : u ∈ unipRad (w.adicCompletion E) (stdBlocks n h)) :
    iota N w u ∈ unipRad (Ad E) (stdBlocks n h) := by sorry
