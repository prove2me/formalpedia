-- Prove2me | Theorems.hex_e3.hex_9b.Thm_SymQStab_Half_Certificate_C4_B6_P02_g05
-- name    : SymQStab.Half.Certificate.C4_B6_P02_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:29.138439+00:00
-- url     : https://prove2.me/theorems/e39bc0c6-c670-52e7-939d-404caa2f9735
-- title:
--   Exact Check 4 witness trees for B6 P02, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B6_P02.lean#L806-L844

import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

theorem SymQStab.Half.Certificate.C4_B6_P02_g05 :
    (evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 40888700 54780745) (.lf 40848770 54660954)) (.spC (.lf 40729290 54262662) (.spC (.lf 40649741 54143338) (.lf 40649741 54143338)))) (.spC (.spC (.spC (.lf 40570306 53904802) (.lf 40570306 53904802)) (.spC (.lf 40491145 53667317) (.lf 40491145 53667317))) (.spC (.spC (.lf 40412137 53430373) (.lf 40412137 53430373)) (.spC (.lf 40372711 53233240) (.spT (.lf 43789629 43789629) (.lf 40333284 53174100)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43721496 43721496) (.lf 40295922 53080612)) (.spT (.lf 43654838 43654838) (.lf 40276246 52982233))) (.spC (.spT (.lf 43589626 43589626) (.lf 40236933 52883970)) (.spT (.lf 43525834 43525834) (.lf 40217296 52785783)))) (.spC (.spC (.spT (.lf 43463434 43463434) (.lf 40178097 52687864)) (.spT (.lf 43402401 43402401) (.lf 40178097 52609391))) (.spC (.spT (.lf 43342708 43342708) (.lf 40138890 52511406)) (.spT (.lf 43284332 43284332) (.lf 40099711 52413458))))) (.spC (.spC (.spC (.spT (.lf 43227248 43227248) (.lf 40080140 52335138)) (.spT (.lf 43171433 43171433) (.lf 40060570 52237286))) (.spC (.spT (.lf 43116863 43116863) (.lf 40040999 52159014)) (.spT (.lf 43063518 43063518) (.lf 40021458 52080847)))) (.spC (.spC (.spT (.lf 43011374 43011374) (.lf 39982412 51983138)) (.spT (.lf 42960411 42960411) (.lf 39982412 51924570))) (.spC (.spT (.lf 42910608 42910608) (.lf 39943367 51826919)) (.spT (.lf 42861945 42861945) (.lf 39943367 51748904))))))) = true) := by sorry
