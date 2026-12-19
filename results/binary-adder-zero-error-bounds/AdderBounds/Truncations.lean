module

public import AdderBounds.TightLogs
public import AdderBounds.FourCode

@[expose] public section

/-! # All seven pre-loss intervals of Table 3
Both sides of each interval are strict. The finite capacity proofs are separate.
-/
noncomputable section
open Real
namespace AdderBounds.Graph.Config
def displayed (n : ℕ) (r : ℝ) := (n:ℝ)/1000000000 < r ∧ r < ((n:ℝ)+1)/1000000000
def x (j : ℕ) : ℝ := 1-j/10000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem row2 :
    displayed 1320435636 ((logb 2 240 + G 90 (x 203) (1/5) (Q 90 (7/8) 1))/6) := by
  have q0 := Q_literal 90 7 8 1 209956905170420903940994398913196810084228198308910797803214905863952587411602885984074488493965702342076496 2348542582773833227889480596789337027375682548908319870707290971532209025114608443463698998384768703031934976 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simp only [Nat.cast_ofNat] at q0
  rw [q0]
  have h0 := tight 240 1 0 7 62860865942237413766 906890595608518 906890595608519
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 := tight 203 10000 6 0 26174869042527645267 377623537635726 377623537635727
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := tight 18 1 0 4 11778303565638345449 169925001442312 169925001442313
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := tight 89 1 0 6 32975328637246798175 475733430966397 475733430966398
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 := tight 88 1 0 6 31845373111853461575 459431618637297 459431618637298
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 := tight 440203 5000 0 6 31891498835941918500 460097072171295 460097072171296
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h6 := tight 90 1 0 6 34092658697059321024 491853096329674 491853096329675
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h7 := tight 13122306573151306496312149932074800630264262394306924862700931616497036713225180374004655530872856396379781 146783911423364576743092537299333564210980159306769991919205685720763064069663027716481187399048043939495936 4 0 35794078121838305195 516399389995682 516399389995683
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [displayed,G,J,T,g,x] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  constructor <;> linarith only [h0, h1, h2, h3, h4, h5, h6, h7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem row3 :
    displayed 1543858741 ((logb 2 600 + G 41 (x 222) (2/5) (Q 41 (4/5) 2))/6) := by
  have q0 := Q_literal 41 4 5 2 21630594193806584680893369407116107700639018034135040 219902325555200000000000000000000000000000000000000000 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simp only [Nat.cast_ofNat] at q0
  rw [q0]
  have h0 := tight 600 1 0 9 15860503017663858406 228818690495880 228818690495881
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 := tight 111 5000 6 0 35122009325576856554 506703486800656 506703486800657
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := tight 82 5 0 4 2469261259037150100 35623909730721 35623909730722
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := tight 40 1 0 5 22314355131420975572 321928094887362 321928094887363
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 := tight 39 1 0 5 19782574332991988031 285402218862248 285402218862249
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 := tight 97611 2500 0 5 19896355731247586983 287043737452335 287043737452336
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h6 := tight 41 1 0 5 24783616390458125671 357552004618083 357552004618084
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h7 := tight 894620407755944726952952527 9094947017729282379150390625 4 0 45351395962874409258 654282340530306 654282340530307
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [displayed,G,J,T,g,x] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  constructor <;> linarith only [h0, h1, h2, h3, h4, h5, h6, h7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 500 in
private theorem row4 :
    displayed 1751420077 (logb 2 Four.size / 404) := by
  rw [Four.size,Four.weights.1,Four.weights.2.1,Four.weights.2.2]
  have h0 := tight 1002100367987791812015533679213003195607829945210261201510233564717109199471111920136965875623640185028316289108239163009538247973172824302795752632021798513390515204414153561660793359501765875489015596570025918464 1 0 707 39766631714911251727 573711223679602 573711223679603
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [displayed,G,J,T,g,x] at h0 ⊢
  constructor <;> linarith only [h0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem row5 :
    displayed 1905788325 ((logb 2 192 + G 38 (x 287) (1/3) (Q 38 1 1))/4) := by
  have q0 := Q_literal 38 1 1 1 35345263800 274877906944 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simp only [Nat.cast_ofNat,Nat.cast_one,div_one] at q0
  rw [q0]
  have h0 := tight 192 1 0 7 40546510810816438191 584962500721156 584962500721157
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 := tight 287 10000 6 0 60802492714311022931 877194547126238 877194547126239
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := tight 38 3 0 3 45953232937844014970 662965012722429 662965012722430
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := tight 37 1 0 5 14518200984449789723 209453365628949 209453365628950
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 := tight 36 1 0 5 11778303565638345449 169925001442312 169925001442313
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 := tight 180287 5000 0 5 11937621032383142130 172223466634309 172223466634310
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h6 := tight 38 1 0 5 17185025692665922230 247927513443585 247927513443586
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h7 := tight 4418157975 34359738368 3 0 2827892051673879667 40797858391192 40797858391193
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [displayed,G,J,T,g,x] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  constructor <;> linarith only [h0, h1, h2, h3, h4, h5, h6, h7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem row6 :
    displayed 2010472654 ((logb 2 256 + J 70 (x 215) (1/4) (Q 70 1 1))/4) := by
  have q0 := Q_literal 70 1 1 1 112186277816662845432 1180591620717411303424 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simp only [Nat.cast_ofNat,Nat.cast_one,div_one] at q0
  rw [q0]
  have h0 := tight 256 1 0 8 0 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 := tight 43 2000 6 0 31918073951115191846 460480470040010 460480470040011
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := tight 35 2 0 4 8961215868968713259 129283016944966 129283016944967
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := tight 69 1 0 6 7522342123758752566 108524456778169 108524456778170
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 := tight 68 1 0 6 6062462181643484255 87462841250339 87462841250340
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 := tight 68043 1000 0 6 6125677490673662662 88374845378800 88374845378801
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h6 := tight 70 1 0 6 8961215868968713259 129283016944966 129283016944967
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h7 := tight 14023284727082855679 147573952589676412928 4 0 41897844144637693312 604458119714074 604458119714075
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h8 := tight 68043 70000 1 0 66479179677699480333 959091828433833 959091828433834
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h9 := tight 33043 35000 1 0 63560886263280339734 916989754065419 916989754065420
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [displayed,G,J,T,g,x] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  constructor <;> linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem row7 :
    displayed 2083286694 ((logb 2 98304 + 2*G 66 (x 221) (1/4) (Q 66 1 1) +
      G 38 (x 287) (1/3) (Q 38 1 1))/8) := by
  have q0 := Q_literal 66 1 1 1 7219428434016265740 73786976294838206464 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simp only [Nat.cast_ofNat,Nat.cast_one,div_one] at q0
  rw [q0]
  have q1 := Q_literal 38 1 1 1 35345263800 274877906944 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simp only [Nat.cast_ofNat,Nat.cast_one,div_one] at q1
  rw [q1]
  have h0 := tight 98304 1 0 16 40546510810816438191 584962500721156 584962500721157
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 := tight 221 10000 6 0 34670541290124193666 500190179841982 500190179841983
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := tight 33 2 0 4 3077165866675368834 44394119358453 44394119358454
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := tight 65 1 0 6 1550418653596525413 22367813028454 22367813028455
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 := tight 64 1 0 6 0 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 := tight 320221 5000 0 6 69038662829867761 996017364942 996017364943
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h6 := tight 66 1 0 6 3077165866675368834 44394119358453 44394119358454
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h7 := tight 1804857108504066435 18446744073709551616 4 0 44818226468361717944 646590330673439 646590330673440
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h8 := tight 287 10000 6 0 60802492714311022931 877194547126238 877194547126239
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h9 := tight 38 3 0 3 45953232937844014970 662965012722429 662965012722430
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h10 := tight 37 1 0 5 14518200984449789723 209453365628949 209453365628950
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h11 := tight 36 1 0 5 11778303565638345449 169925001442312 169925001442313
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h12 := tight 180287 5000 0 5 11937621032383142130 172223466634309 172223466634310
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h13 := tight 38 1 0 5 17185025692665922230 247927513443585 247927513443586
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h14 := tight 4418157975 34359738368 3 0 2827892051673879667 40797858391192 40797858391193
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [displayed,G,J,T,g,x] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ⊢
  constructor <;> linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem row8 :
    displayed 2168442184 ((logb 2 8192 + J 268 (x 110) (1/8) (Q 268 1 1))/6) := by
  have q0 := Q_literal 268 1 1 1 23094383743338135755397323563053555684614993115089567470223488079811198709347240 474284397516047136454946754595585670566993857190463750305618264096412179005177856 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simp only [Nat.cast_ofNat,Nat.cast_one,div_one] at q0
  rw [q0]
  have h0 := tight 8192 1 0 13 0 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 := tight 11 1000 7 0 34217025773585065786 493647333975210 493647333975211
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := tight 67 2 0 5 4580953603129420313 66089190457772 66089190457773
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := tight 267 1 0 8 4207121392068705435 60695931687553 60695931687554
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 := tight 266 1 0 8 3831886430213659916 55282435501189 55282435501190
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 := tight 133011 500 0 8 3840156764903781646 55401751209628 55401751209629
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h6 := tight 268 1 0 8 4580953603129420313 66089190457772 66089190457773
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h7 := tight 2886797967917266969424665445381694460576874139386195933777936009976399838668405 59285549689505892056868344324448208820874232148807968788202283012051522375647232 5 0 44351822624327259324 639861545545038 639861545545039
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h8 := tight 133011 134000 1 0 68573921217768892262 989312560751856 989312560751857
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h9 := tight 66011 67000 1 0 67827595597472558931 978545358038957 978545358038958
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [displayed,G,J,T,g,x] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  constructor <;> linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem truncations :
    displayed 1320435636 ((logb 2 240 + G 90 (x 203) (1/5) (Q 90 (7/8) 1))/6) ∧
    displayed 1543858741 ((logb 2 600 + G 41 (x 222) (2/5) (Q 41 (4/5) 2))/6) ∧
    displayed 1751420077 (logb 2 Four.size / 404) ∧
    displayed 1905788325 ((logb 2 192 + G 38 (x 287) (1/3) (Q 38 1 1))/4) ∧
    displayed 2010472654 ((logb 2 256 + J 70 (x 215) (1/4) (Q 70 1 1))/4) ∧
    displayed 2083286694 ((logb 2 98304 + 2*G 66 (x 221) (1/4) (Q 66 1 1) +
      G 38 (x 287) (1/3) (Q 38 1 1))/8) ∧
    displayed 2168442184 ((logb 2 8192 + J 268 (x 110) (1/8) (Q 268 1 1))/6) :=
  ⟨row2,row3,row4,row5,row6,row7,row8⟩
end AdderBounds.Graph.Config
