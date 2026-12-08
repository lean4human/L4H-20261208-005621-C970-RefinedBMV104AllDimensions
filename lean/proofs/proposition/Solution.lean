-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.Quantum.Analysis.RefinedBMV.TenFour

/- The (10,4) Gram argument below is adapted from TrureTuring's
RefinedBMV/TenFour.lean at the pinned revision (Apache-2.0).
The coefficient check uses the same term list with intermediate coefficient lists. -/

open Matrix NormedSpace
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open private coefficients cyclicRep addTerm coefficientsVanish coefficients_sound
  scaleTerms gapTerms traceWord traceWord_cyclicRep
  weightedSum weightedSum_append weightedSum_scale eval_gapTerms eval_gramTerms
  weightedGram_nonneg_of_ldl orderedTraceSum_re real_rat_mul fourthWordTraceSum
  exponentialLowerOfRoot from D5.S3.Quantum.Analysis.RefinedBMV67
open private Algebra84.ldlChecks_sound from D5.S3.Quantum.Analysis.RefinedBMV84
open private RefinedBMV.WeightedGram67.comparator104 RefinedBMV.WeightedGram67.comparator104_eval
  RefinedBMV.WeightedGram67.certificate104 RefinedBMV.WeightedGram67.singleton104
  RefinedBMV.WeightedGram67.G104₀ RefinedBMV.WeightedGram67.G104₁ RefinedBMV.WeightedGram67.G104₂
  RefinedBMV.WeightedGram67.words104₀ RefinedBMV.WeightedGram67.words104₁ RefinedBMV.WeightedGram67.words104₂
  RefinedBMV.WeightedGram67.d104₀ RefinedBMV.WeightedGram67.d104₁ RefinedBMV.WeightedGram67.d104₂
  RefinedBMV.WeightedGram67.F104₀ RefinedBMV.WeightedGram67.F104₁ RefinedBMV.WeightedGram67.F104₂
  RefinedBMV.WeightedGram67.ldl104₀ RefinedBMV.WeightedGram67.ldl104₁ RefinedBMV.WeightedGram67.ldl104₂
  from D5.S3.Quantum.Analysis.RefinedBMV.TenFour

open RefinedBMV RefinedBMV.WeightedGram67

private abbrev BMVTerms := List (ℚ × List Bool)

private def bmvEnumerate : ℕ → ℕ → ℕ → List (List Bool)
  | 0, _, _ => [[]]
  | _ + 1, 0, 0 => [[]]
  | fuel + 1, 0, m + 1 => (bmvEnumerate fuel 0 m).map (false :: ·)
  | fuel + 1, n + 1, 0 => (bmvEnumerate fuel n 0).map (true :: ·)
  | fuel + 1, n + 1, m + 1 =>
    (bmvEnumerate fuel n (m + 1)).map (true :: ·) ++
      (bmvEnumerate fuel (n + 1) m).map (false :: ·)

private theorem bmvEnumerate_eq (fuel n m : ℕ) (h : n + m ≤ fuel) :
    bmvEnumerate fuel n m = RefinedBMV.balancedWords n m := by
  induction fuel generalizing n m with
  | zero =>
    have hn : n = 0 := by omega
    have hm : m = 0 := by omega
    subst n
    subst m
    simp only [bmvEnumerate, RefinedBMV.balancedWords]
  | succ fuel ih =>
    cases n with
    | zero =>
      cases m with
      | zero => simp only [bmvEnumerate, RefinedBMV.balancedWords]
      | succ m => simp only [bmvEnumerate, RefinedBMV.balancedWords, ih 0 m (by omega)]
    | succ n =>
      cases m with
      | zero => simp only [bmvEnumerate, RefinedBMV.balancedWords, ih n 0 (by omega)]
      | succ m => simp only [bmvEnumerate, RefinedBMV.balancedWords,
          ih n (m + 1) (by omega), ih (n + 1) m (by omega)]

private def bmvInput : BMVTerms :=
  scaleTerms 10080
    (scaleTerms (1 / (((10 : ℕ) + 4 : ℕ) : ℚ)) ((bmvEnumerate 14 10 4).map fun w => (1, w)) ++
      [(-(143 / 2), RefinedBMV.WeightedGram67.comparator104)]) ++ scaleTerms (-1) RefinedBMV.WeightedGram67.certificate104

private theorem bmvInput_eq :
    bmvInput = scaleTerms 10080 (gapTerms 10 (143 / 2) RefinedBMV.WeightedGram67.comparator104) ++
      scaleTerms (-1) RefinedBMV.WeightedGram67.certificate104 := by
  simp only [bmvInput, bmvEnumerate_eq 14 10 4 (by omega), gapTerms]

private def bmvCoefficientStep (p acc : BMVTerms) : BMVTerms :=
  p.foldr (fun t ts => addTerm (t.1, cyclicRep t.2) ts) acc

private theorem bmvCoefficientsAppend (p q : BMVTerms) :
    coefficients (p ++ q) = bmvCoefficientStep p (coefficients q) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
      simp only [bmvCoefficientStep] at ih
      simp only [List.cons_append, coefficients, bmvCoefficientStep, List.foldr_cons, ih]

private theorem bmvCoefficientChunk (p : BMVTerms) (offset count : ℕ) (acc next : BMVTerms)
    (tail : coefficients (p.drop (offset + count)) = acc)
    (head : bmvCoefficientStep ((p.drop offset).take count) acc = next) :
    coefficients (p.drop offset) = next := by
  calc
    _ = coefficients (((p.drop offset).take count) ++ (p.drop offset).drop count) :=
      congrArg coefficients (List.take_append_drop count (p.drop offset)).symm
    _ = _ := by rw [bmvCoefficientsAppend, List.drop_drop, tail, head]

/- Each word below represents its cyclic rotation class. -/

private def bmvClass0 : List Bool := [false, false, false, false, true, true, true, true, true, true, true, true, true, true]

private def bmvClass1 : List Bool := [false, false, false, true, false, true, true, true, true, true, true, true, true, true]

private def bmvClass2 : List Bool := [false, false, false, true, true, false, true, true, true, true, true, true, true, true]

private def bmvClass3 : List Bool := [false, false, false, true, true, true, false, true, true, true, true, true, true, true]

private def bmvClass4 : List Bool := [false, false, false, true, true, true, true, false, true, true, true, true, true, true]

private def bmvClass5 : List Bool := [false, false, false, true, true, true, true, true, false, true, true, true, true, true]

private def bmvClass6 : List Bool := [false, false, false, true, true, true, true, true, true, false, true, true, true, true]

private def bmvClass7 : List Bool := [false, false, false, true, true, true, true, true, true, true, false, true, true, true]

private def bmvClass8 : List Bool := [false, false, false, true, true, true, true, true, true, true, true, false, true, true]

private def bmvClass9 : List Bool := [false, false, false, true, true, true, true, true, true, true, true, true, false, true]

private def bmvClass10 : List Bool := [false, false, true, false, false, true, true, true, true, true, true, true, true, true]

private def bmvClass11 : List Bool := [false, false, true, false, true, false, true, true, true, true, true, true, true, true]

private def bmvClass12 : List Bool := [false, false, true, false, true, true, false, true, true, true, true, true, true, true]

private def bmvClass13 : List Bool := [false, false, true, false, true, true, true, false, true, true, true, true, true, true]

private def bmvClass14 : List Bool := [false, false, true, false, true, true, true, true, false, true, true, true, true, true]

private def bmvClass15 : List Bool := [false, false, true, false, true, true, true, true, true, false, true, true, true, true]

private def bmvClass16 : List Bool := [false, false, true, false, true, true, true, true, true, true, false, true, true, true]

private def bmvClass17 : List Bool := [false, false, true, false, true, true, true, true, true, true, true, false, true, true]

private def bmvClass18 : List Bool := [false, false, true, false, true, true, true, true, true, true, true, true, false, true]

private def bmvClass19 : List Bool := [false, false, true, true, false, false, true, true, true, true, true, true, true, true]

private def bmvClass20 : List Bool := [false, false, true, true, false, true, false, true, true, true, true, true, true, true]

private def bmvClass21 : List Bool := [false, false, true, true, false, true, true, false, true, true, true, true, true, true]

private def bmvClass22 : List Bool := [false, false, true, true, false, true, true, true, false, true, true, true, true, true]

private def bmvClass23 : List Bool := [false, false, true, true, false, true, true, true, true, false, true, true, true, true]

private def bmvClass24 : List Bool := [false, false, true, true, false, true, true, true, true, true, false, true, true, true]

private def bmvClass25 : List Bool := [false, false, true, true, false, true, true, true, true, true, true, false, true, true]

private def bmvClass26 : List Bool := [false, false, true, true, false, true, true, true, true, true, true, true, false, true]

private def bmvClass27 : List Bool := [false, false, true, true, true, false, false, true, true, true, true, true, true, true]

private def bmvClass28 : List Bool := [false, false, true, true, true, false, true, false, true, true, true, true, true, true]

private def bmvClass29 : List Bool := [false, false, true, true, true, false, true, true, false, true, true, true, true, true]

private def bmvClass30 : List Bool := [false, false, true, true, true, false, true, true, true, false, true, true, true, true]

private def bmvClass31 : List Bool := [false, false, true, true, true, false, true, true, true, true, false, true, true, true]

private def bmvClass32 : List Bool := [false, false, true, true, true, false, true, true, true, true, true, false, true, true]

private def bmvClass33 : List Bool := [false, false, true, true, true, false, true, true, true, true, true, true, false, true]

private def bmvClass34 : List Bool := [false, false, true, true, true, true, false, false, true, true, true, true, true, true]

private def bmvClass35 : List Bool := [false, false, true, true, true, true, false, true, false, true, true, true, true, true]

private def bmvClass36 : List Bool := [false, false, true, true, true, true, false, true, true, false, true, true, true, true]

private def bmvClass37 : List Bool := [false, false, true, true, true, true, false, true, true, true, false, true, true, true]

private def bmvClass38 : List Bool := [false, false, true, true, true, true, false, true, true, true, true, false, true, true]

private def bmvClass39 : List Bool := [false, false, true, true, true, true, false, true, true, true, true, true, false, true]

private def bmvClass40 : List Bool := [false, false, true, true, true, true, true, false, false, true, true, true, true, true]

private def bmvClass41 : List Bool := [false, false, true, true, true, true, true, false, true, false, true, true, true, true]

private def bmvClass42 : List Bool := [false, false, true, true, true, true, true, false, true, true, false, true, true, true]

private def bmvClass43 : List Bool := [false, false, true, true, true, true, true, false, true, true, true, false, true, true]

private def bmvClass44 : List Bool := [false, false, true, true, true, true, true, false, true, true, true, true, false, true]

private def bmvClass45 : List Bool := [false, false, true, true, true, true, true, true, false, true, false, true, true, true]

private def bmvClass46 : List Bool := [false, false, true, true, true, true, true, true, false, true, true, false, true, true]

private def bmvClass47 : List Bool := [false, false, true, true, true, true, true, true, false, true, true, true, false, true]

private def bmvClass48 : List Bool := [false, false, true, true, true, true, true, true, true, false, true, false, true, true]

private def bmvClass49 : List Bool := [false, false, true, true, true, true, true, true, true, false, true, true, false, true]

private def bmvClass50 : List Bool := [false, false, true, true, true, true, true, true, true, true, false, true, false, true]

private def bmvClass51 : List Bool := [false, true, false, true, false, true, false, true, true, true, true, true, true, true]

private def bmvClass52 : List Bool := [false, true, false, true, false, true, true, false, true, true, true, true, true, true]

private def bmvClass53 : List Bool := [false, true, false, true, false, true, true, true, false, true, true, true, true, true]

private def bmvClass54 : List Bool := [false, true, false, true, false, true, true, true, true, false, true, true, true, true]

private def bmvClass55 : List Bool := [false, true, false, true, false, true, true, true, true, true, false, true, true, true]

private def bmvClass56 : List Bool := [false, true, false, true, false, true, true, true, true, true, true, false, true, true]

private def bmvClass57 : List Bool := [false, true, false, true, true, false, true, false, true, true, true, true, true, true]

private def bmvClass58 : List Bool := [false, true, false, true, true, false, true, true, false, true, true, true, true, true]

private def bmvClass59 : List Bool := [false, true, false, true, true, false, true, true, true, false, true, true, true, true]

private def bmvClass60 : List Bool := [false, true, false, true, true, false, true, true, true, true, false, true, true, true]

private def bmvClass61 : List Bool := [false, true, false, true, true, false, true, true, true, true, true, false, true, true]

private def bmvClass62 : List Bool := [false, true, false, true, true, true, false, true, false, true, true, true, true, true]

private def bmvClass63 : List Bool := [false, true, false, true, true, true, false, true, true, false, true, true, true, true]

private def bmvClass64 : List Bool := [false, true, false, true, true, true, false, true, true, true, false, true, true, true]

private def bmvClass65 : List Bool := [false, true, false, true, true, true, false, true, true, true, true, false, true, true]

private def bmvClass66 : List Bool := [false, true, false, true, true, true, true, false, true, false, true, true, true, true]

private def bmvClass67 : List Bool := [false, true, false, true, true, true, true, false, true, true, false, true, true, true]

private def bmvClass68 : List Bool := [false, true, false, true, true, true, true, false, true, true, true, false, true, true]

private def bmvClass69 : List Bool := [false, true, false, true, true, true, true, true, false, true, true, false, true, true]

private def bmvClass70 : List Bool := [false, true, true, false, true, true, false, true, true, false, true, true, true, true]

private def bmvClass71 : List Bool := [false, true, true, false, true, true, false, true, true, true, false, true, true, true]

private def bmvClass72 : List Bool := [false, true, true, false, true, true, true, false, true, true, false, true, true, true]

private theorem bmvCoefficients1704 : coefficients (bmvInput.drop 1704) = [] := by
  decide +kernel

private def bmvState1680 : BMVTerms :=
  [(-5616, bmvClass5), (-5616, bmvClass44), (-74844, bmvClass43), (76932, bmvClass42),
   (11232, bmvClass41), (5616, bmvClass40), (-5616, bmvClass14), (-5616, bmvClass54),
   (-74844, bmvClass68), (76932, bmvClass67), (5616, bmvClass66), (-37944, bmvClass22),
   (-37944, bmvClass59), (-834336, bmvClass71), (830160, bmvClass72), (37944, bmvClass29),
   (37944, bmvClass63)]

private theorem bmvCoefficients1680 :
    coefficients (bmvInput.drop 1680) = bmvState1680 := by
  refine bmvCoefficientChunk bmvInput 1680 24 [] bmvState1680
    bmvCoefficients1704 ?_
  decide +kernel

private def bmvState1632 : BMVTerms :=
  [(-12276, bmvClass5), (-12708, bmvClass44), (-74844, bmvClass43), (76716, bmvClass42),
   (15264, bmvClass41), (13248, bmvClass40), (-12276, bmvClass14), (-12708, bmvClass54),
   (-74844, bmvClass68), (76716, bmvClass67), (13248, bmvClass66), (-74844, bmvClass22),
   (-74844, bmvClass59), (-834336, bmvClass71), (830160, bmvClass72), (76932, bmvClass29),
   (76932, bmvClass63), (12456, bmvClass35), (-3168, bmvClass10), (-3168, bmvClass50),
   (4896, bmvClass19), (-2448, bmvClass49), (2808, bmvClass48), (-17136, bmvClass27),
   (-864, bmvClass47), (7344, bmvClass46), (-9216, bmvClass45), (14400, bmvClass34),
   (-3168, bmvClass11), (-3168, bmvClass51), (2448, bmvClass20), (-2448, bmvClass56),
   (360, bmvClass57), (-2232, bmvClass28), (-864, bmvClass55), (3456, bmvClass69),
   (1008, bmvClass62)]

private theorem bmvCoefficients1632 :
    coefficients (bmvInput.drop 1632) = bmvState1632 := by
  refine bmvCoefficientChunk bmvInput 1632 48 bmvState1680 bmvState1632
    bmvCoefficients1680 ?_
  decide +kernel

private def bmvState1584 : BMVTerms :=
  [(-12276, bmvClass5), (-12708, bmvClass44), (-56340, bmvClass43), (55548, bmvClass42),
   (8136, bmvClass41), (-17280, bmvClass40), (-12276, bmvClass14), (-12708, bmvClass54),
   (-47700, bmvClass68), (60588, bmvClass67), (4608, bmvClass66), (-74844, bmvClass22),
   (-74340, bmvClass59), (-830880, bmvClass71), (829224, bmvClass72), (72468, bmvClass29),
   (78228, bmvClass63), (33840, bmvClass35), (-3168, bmvClass10), (-3168, bmvClass50),
   (4896, bmvClass19), (-2448, bmvClass49), (2808, bmvClass48), (-19368, bmvClass27),
   (-864, bmvClass47), (7344, bmvClass46), (-9324, bmvClass45), (29808, bmvClass34),
   (-3168, bmvClass11), (-3168, bmvClass51), (2808, bmvClass20), (-2448, bmvClass56),
   (720, bmvClass57), (-12456, bmvClass28), (-864, bmvClass55), (1296, bmvClass69),
   (-12492, bmvClass62), (360, bmvClass38), (288, bmvClass37), (14832, bmvClass36),
   (-2448, bmvClass12), (-2448, bmvClass52), (3888, bmvClass21), (-8712, bmvClass61),
   (-2160, bmvClass58), (5760, bmvClass60), (3528, bmvClass70), (1656, bmvClass65),
   (18000, bmvClass64)]

private theorem bmvCoefficients1584 :
    coefficients (bmvInput.drop 1584) = bmvState1584 := by
  refine bmvCoefficientChunk bmvInput 1584 48 bmvState1632 bmvState1584
    bmvCoefficients1632 ?_
  decide +kernel

private def bmvState1536 : BMVTerms :=
  [(-12276, bmvClass5), (-12708, bmvClass44), (-55332, bmvClass43), (38052, bmvClass42),
   (17712, bmvClass41), (-17280, bmvClass40), (-12276, bmvClass14), (-12708, bmvClass54),
   (-46692, bmvClass68), (44388, bmvClass67), (-4032, bmvClass66), (-56340, bmvClass22),
   (-20700, bmvClass59), (-715536, bmvClass71), (740664, bmvClass72), (50292, bmvClass29),
   (36252, bmvClass63), (25488, bmvClass35), (-3168, bmvClass10), (-3168, bmvClass50),
   (4896, bmvClass19), (-2448, bmvClass49), (2808, bmvClass48), (-20592, bmvClass27),
   (-864, bmvClass47), (11844, bmvClass46), (-19476, bmvClass45), (43056, bmvClass34),
   (-3168, bmvClass11), (-3168, bmvClass51), (2808, bmvClass20), (-2448, bmvClass56),
   (720, bmvClass57), (-12672, bmvClass28), (-864, bmvClass55), (5796, bmvClass69),
   (-26820, bmvClass62), (360, bmvClass38), (13824, bmvClass37), (26352, bmvClass36),
   (-2448, bmvClass12), (-2448, bmvClass52), (7344, bmvClass21), (-8712, bmvClass61),
   (1296, bmvClass58), (7416, bmvClass60), (30024, bmvClass70), (7416, bmvClass65),
   (-19872, bmvClass64), (5688, bmvClass31), (-25488, bmvClass30), (-864, bmvClass13),
   (-864, bmvClass53)]

private theorem bmvCoefficients1536 :
    coefficients (bmvInput.drop 1536) = bmvState1536 := by
  refine bmvCoefficientChunk bmvInput 1536 48 bmvState1584 bmvState1536
    bmvCoefficients1584 ?_
  decide +kernel

private def bmvState1488 : BMVTerms :=
  [(-12276, bmvClass5), (-12024, bmvClass44), (-37332, bmvClass43), (38052, bmvClass42),
   (18936, bmvClass41), (-26496, bmvClass40), (-12708, bmvClass14), (-12456, bmvClass54),
   (-19692, bmvClass68), (27972, bmvClass67), (-18072, bmvClass66), (-38340, bmvClass22),
   (-20196, bmvClass59), (-674856, bmvClass71), (711792, bmvClass72), (32796, bmvClass29),
   (27972, bmvClass63), (17136, bmvClass35), (-3168, bmvClass10), (-3168, bmvClass50),
   (8352, bmvClass19), (-2448, bmvClass49), (4284, bmvClass48), (-35568, bmvClass27),
   (-684, bmvClass47), (11844, bmvClass46), (-19476, bmvClass45), (57528, bmvClass34),
   (-3168, bmvClass11), (-3168, bmvClass51), (6264, bmvClass20), (-2448, bmvClass56),
   (2196, bmvClass57), (-22824, bmvClass28), (-684, bmvClass55), (5796, bmvClass69),
   (-26820, bmvClass62), (648, bmvClass38), (1368, bmvClass37), (28008, bmvClass36),
   (-2448, bmvClass12), (-2448, bmvClass52), (11448, bmvClass21), (-8712, bmvClass61),
   (-720, bmvClass58), (14760, bmvClass60), (49320, bmvClass70), (9072, bmvClass65),
   (-74808, bmvClass64), (11376, bmvClass31), (1368, bmvClass30), (-864, bmvClass13),
   (-864, bmvClass53), (648, bmvClass23)]

private theorem bmvCoefficients1488 :
    coefficients (bmvInput.drop 1488) = bmvState1488 := by
  refine bmvCoefficientChunk bmvInput 1488 48 bmvState1536 bmvState1488
    bmvCoefficients1536 ?_
  decide +kernel

private def bmvState1440 : BMVTerms :=
  [(-12276, bmvClass5), (-12024, bmvClass44), (-37332, bmvClass43), (33444, bmvClass42),
   (21168, bmvClass41), (-24480, bmvClass40), (-12024, bmvClass14), (-11772, bmvClass54),
   (-19188, bmvClass68), (28620, bmvClass67), (-16056, bmvClass66), (-37332, bmvClass22),
   (-19188, bmvClass59), (-671616, bmvClass71), (710856, bmvClass72), (33444, bmvClass29),
   (28620, bmvClass63), (21168, bmvClass35), (-12438, bmvClass10), (-12150, bmvClass50),
   (11808, bmvClass19), (-3816, bmvClass49), (7740, bmvClass48), (-36792, bmvClass27),
   (-684, bmvClass47), (15948, bmvClass46), (-20700, bmvClass45), (59760, bmvClass34),
   (-12150, bmvClass11), (-12150, bmvClass51), (7740, bmvClass20), (-3816, bmvClass56),
   (3672, bmvClass57), (-20700, bmvClass28), (-684, bmvClass55), (3780, bmvClass69),
   (-24696, bmvClass62), (648, bmvClass38), (1368, bmvClass37), (29664, bmvClass36),
   (-3816, bmvClass12), (-3816, bmvClass52), (15948, bmvClass21), (-17496, bmvClass61),
   (3780, bmvClass58), (14760, bmvClass60), (52992, bmvClass70), (14760, bmvClass65),
   (-74808, bmvClass64), (11376, bmvClass31), (1368, bmvClass30), (-684, bmvClass13),
   (-684, bmvClass53), (648, bmvClass23), (-2808, bmvClass0), (-2808, bmvClass9)]

private theorem bmvCoefficients1440 :
    coefficients (bmvInput.drop 1440) = bmvState1440 := by
  refine bmvCoefficientChunk bmvInput 1440 48 bmvState1488 bmvState1440
    bmvCoefficients1488 ?_
  decide +kernel

private def bmvState1392 : BMVTerms :=
  [(-11916, bmvClass5), (-8856, bmvClass44), (-34308, bmvClass43), (35988, bmvClass42),
   (26256, bmvClass41), (-21936, bmvClass40), (-11664, bmvClass14), (-8604, bmvClass54),
   (-16164, bmvClass68), (31164, bmvClass67), (-13512, bmvClass66), (-37332, bmvClass22),
   (-19188, bmvClass59), (-671616, bmvClass71), (710856, bmvClass72), (33444, bmvClass29),
   (28620, bmvClass63), (21960, bmvClass35), (-12726, bmvClass10), (-12726, bmvClass50),
   (1872, bmvClass19), (-7848, bmvClass49), (-36, bmvClass48), (-30384, bmvClass27),
   (-7020, bmvClass47), (5220, bmvClass46), (-22068, bmvClass45), (60552, bmvClass34),
   (-12438, bmvClass11), (-12438, bmvClass51), (6732, bmvClass20), (-7560, bmvClass56),
   (4824, bmvClass57), (-18252, bmvClass28), (-3996, bmvClass55), (13500, bmvClass69),
   (-23904, bmvClass62), (648, bmvClass38), (1368, bmvClass37), (29664, bmvClass36),
   (-3816, bmvClass12), (-3816, bmvClass52), (15948, bmvClass21), (-17496, bmvClass61),
   (3780, bmvClass58), (14760, bmvClass60), (52992, bmvClass70), (14760, bmvClass65),
   (-74808, bmvClass64), (11376, bmvClass31), (1368, bmvClass30), (-684, bmvClass13),
   (-684, bmvClass53), (648, bmvClass23), (-2808, bmvClass0), (-2808, bmvClass9),
   (-2808, bmvClass8), (-6048, bmvClass7), (-5976, bmvClass6), (-2808, bmvClass1),
   (-2808, bmvClass18), (-2808, bmvClass17), (-6048, bmvClass16), (-5976, bmvClass15)]

private theorem bmvCoefficients1392 :
    coefficients (bmvInput.drop 1392) = bmvState1392 := by
  refine bmvCoefficientChunk bmvInput 1392 48 bmvState1440 bmvState1392
    bmvCoefficients1440 ?_
  decide +kernel

private def bmvState1344 : BMVTerms :=
  [(-11916, bmvClass5), (-12816, bmvClass44), (-19404, bmvClass43), (48036, bmvClass42),
   (26400, bmvClass41), (-21864, bmvClass40), (-11664, bmvClass14), (-12564, bmvClass54),
   (-1260, bmvClass68), (43212, bmvClass67), (-13440, bmvClass66), (-36972, bmvClass22),
   (-16020, bmvClass59), (-668592, bmvClass71), (713400, bmvClass72), (35892, bmvClass29),
   (29412, bmvClass63), (22728, bmvClass35), (-12726, bmvClass10), (-12726, bmvClass50),
   (1872, bmvClass19), (-7848, bmvClass49), (-36, bmvClass48), (-30384, bmvClass27),
   (-7020, bmvClass47), (5220, bmvClass46), (-22068, bmvClass45), (61320, bmvClass34),
   (-12726, bmvClass11), (-12726, bmvClass51), (-2196, bmvClass20), (-7848, bmvClass56),
   (-4104, bmvClass57), (-14292, bmvClass28), (-7020, bmvClass55), (-6948, bmvClass69),
   (-26064, bmvClass62), (7416, bmvClass38), (8568, bmvClass37), (32808, bmvClass36),
   (-4104, bmvClass12), (-4104, bmvClass52), (14940, bmvClass21), (-21240, bmvClass61),
   (4932, bmvClass58), (11448, bmvClass60), (62712, bmvClass70), (14760, bmvClass65),
   (-74808, bmvClass64), (11376, bmvClass31), (1368, bmvClass30), (-684, bmvClass13),
   (-684, bmvClass53), (-5328, bmvClass23), (-2808, bmvClass0), (-2808, bmvClass9),
   (-2808, bmvClass8), (-6048, bmvClass7), (-5976, bmvClass6), (-2808, bmvClass1),
   (-2808, bmvClass18), (-2808, bmvClass17), (-6048, bmvClass16), (-5976, bmvClass15),
   (360, bmvClass39), (-2808, bmvClass2), (-2808, bmvClass26), (-2808, bmvClass25),
   (-6048, bmvClass24)]

private theorem bmvCoefficients1344 :
    coefficients (bmvInput.drop 1344) = bmvState1344 := by
  refine bmvCoefficientChunk bmvInput 1344 48 bmvState1392 bmvState1344
    bmvCoefficients1392 ?_
  decide +kernel

private def bmvState1296 : BMVTerms :=
  [(-11916, bmvClass5), (-12816, bmvClass44), (-22260, bmvClass43), (10524, bmvClass42),
   (18120, bmvClass41), (-552, bmvClass40), (-11664, bmvClass14), (-12564, bmvClass54),
   (2652, bmvClass68), (43212, bmvClass67), (-13440, bmvClass66), (-43740, bmvClass22),
   (-6444, bmvClass59), (-580512, bmvClass71), (738168, bmvClass72), (46140, bmvClass29),
   (60348, bmvClass63), (20136, bmvClass35), (-12726, bmvClass10), (-12726, bmvClass50),
   (864, bmvClass19), (-7848, bmvClass49), (-1044, bmvClass48), (-23952, bmvClass27),
   (-7020, bmvClass47), (4212, bmvClass46), (-15756, bmvClass45), (26976, bmvClass34),
   (-12726, bmvClass11), (-12726, bmvClass51), (-2196, bmvClass20), (-7848, bmvClass56),
   (-4104, bmvClass57), (-11820, bmvClass28), (-7020, bmvClass55), (-6948, bmvClass69),
   (-23712, bmvClass62), (2160, bmvClass38), (29448, bmvClass37), (48432, bmvClass36),
   (-4104, bmvClass12), (-4104, bmvClass52), (14940, bmvClass21), (-21240, bmvClass61),
   (4932, bmvClass58), (11448, bmvClass60), (62712, bmvClass70), (-8784, bmvClass65),
   (-92736, bmvClass64), (-29160, bmvClass31), (-13896, bmvClass30), (-3708, bmvClass13),
   (-3348, bmvClass53), (-5328, bmvClass23), (-2808, bmvClass0), (-2808, bmvClass9),
   (-2808, bmvClass8), (-6048, bmvClass7), (-5976, bmvClass6), (-2808, bmvClass1),
   (-2808, bmvClass18), (-2808, bmvClass17), (-6048, bmvClass16), (-5976, bmvClass15),
   (360, bmvClass39), (-2808, bmvClass2), (-2808, bmvClass26), (-2808, bmvClass25),
   (-6048, bmvClass24), (-5832, bmvClass32), (-6048, bmvClass3), (-6048, bmvClass33)]

private theorem bmvCoefficients1296 :
    coefficients (bmvInput.drop 1296) = bmvState1296 := by
  refine bmvCoefficientChunk bmvInput 1296 48 bmvState1344 bmvState1296
    bmvCoefficients1344 ?_
  decide +kernel

private def bmvState1248 : BMVTerms :=
  [(-11916, bmvClass5), (-12816, bmvClass44), (-22260, bmvClass43), (21540, bmvClass42),
   (6168, bmvClass41), (20760, bmvClass40), (-11664, bmvClass14), (-12564, bmvClass54),
   (12228, bmvClass68), (20964, bmvClass67), (-53904, bmvClass66), (-43740, bmvClass22),
   (-25596, bmvClass59), (-442056, bmvClass71), (831984, bmvClass72), (8628, bmvClass29),
   (-11580, bmvClass63), (11856, bmvClass35), (-12726, bmvClass10), (-12726, bmvClass50),
   (864, bmvClass19), (-7848, bmvClass49), (359, bmvClass48), (-21504, bmvClass27),
   (-7020, bmvClass47), (12780, bmvClass46), (-17028, bmvClass45), (25392, bmvClass34),
   (-12726, bmvClass11), (-12726, bmvClass51), (-1044, bmvClass20), (-7848, bmvClass56),
   (-1549, bmvClass57), (-13980, bmvClass28), (-7020, bmvClass55), (2772, bmvClass69),
   (-29592, bmvClass62), (2160, bmvClass38), (29448, bmvClass37), (64992, bmvClass36),
   (-7848, bmvClass12), (-7848, bmvClass52), (-5508, bmvClass21), (-13977, bmvClass61),
   (-6841, bmvClass58), (-5040, bmvClass60), (-52272, bmvClass70), (9432, bmvClass65),
   (-15696, bmvClass64), (-29160, bmvClass31), (-13896, bmvClass30), (-3708, bmvClass13),
   (-3348, bmvClass53), (-5328, bmvClass23), (-2808, bmvClass0), (-2808, bmvClass9),
   (-2808, bmvClass8), (-6048, bmvClass7), (-5976, bmvClass6), (-2808, bmvClass1),
   (-2808, bmvClass18), (-2808, bmvClass17), (-6048, bmvClass16), (-5976, bmvClass15),
   (360, bmvClass39), (-2808, bmvClass2), (-2808, bmvClass26), (-2808, bmvClass25),
   (-6048, bmvClass24), (-5832, bmvClass32), (-6048, bmvClass3), (-6048, bmvClass33)]

private theorem bmvCoefficients1248 :
    coefficients (bmvInput.drop 1248) = bmvState1248 := by
  refine bmvCoefficientChunk bmvInput 1248 48 bmvState1296 bmvState1248
    bmvCoefficients1296 ?_
  decide +kernel

private def bmvState1200 : BMVTerms :=
  [(-11916, bmvClass5), (-8716, bmvClass44), (-22260, bmvClass43), (21540, bmvClass42),
   (6168, bmvClass41), (20760, bmvClass40), (-15624, bmvClass14), (-12424, bmvClass54),
   (-12396, bmvClass68), (-6756, bmvClass67), (-30780, bmvClass66), (-38508, bmvClass22),
   (-6592, bmvClass59), (-369840, bmvClass71), (594552, bmvClass72), (-38235, bmvClass29),
   (-11148, bmvClass63), (-6030, bmvClass35), (-12726, bmvClass10), (-12726, bmvClass50),
   (359, bmvClass19), (-7848, bmvClass49), (359, bmvClass48), (-17028, bmvClass27),
   (-7020, bmvClass47), (12780, bmvClass46), (-17028, bmvClass45), (-10632, bmvClass34),
   (-12726, bmvClass11), (-12726, bmvClass51), (-1549, bmvClass20), (-7848, bmvClass56),
   (-1549, bmvClass57), (-9504, bmvClass28), (-7020, bmvClass55), (2772, bmvClass69),
   (-29592, bmvClass62), (1743, bmvClass38), (15009, bmvClass37), (20352, bmvClass36),
   (-7848, bmvClass12), (-7848, bmvClass52), (-6013, bmvClass21), (-13977, bmvClass61),
   (-6841, bmvClass58), (13176, bmvClass60), (35424, bmvClass70), (11679, bmvClass65),
   (29808, bmvClass64), (18216, bmvClass31), (16233, bmvClass30), (-7020, bmvClass13),
   (-6660, bmvClass53), (-18303, bmvClass23), (-2808, bmvClass0), (-2808, bmvClass9),
   (-2808, bmvClass8), (-6048, bmvClass7), (-5976, bmvClass6), (-2808, bmvClass1),
   (-2808, bmvClass18), (-2808, bmvClass17), (-6048, bmvClass16), (-5976, bmvClass15),
   (-5616, bmvClass39), (-2808, bmvClass2), (-2808, bmvClass26), (-2808, bmvClass25),
   (-6264, bmvClass24), (-5832, bmvClass32), (-6048, bmvClass3), (-6048, bmvClass33),
   (-5976, bmvClass4)]

private theorem bmvCoefficients1200 :
    coefficients (bmvInput.drop 1200) = bmvState1200 := by
  refine bmvCoefficientChunk bmvInput 1200 48 bmvState1248 bmvState1200
    bmvCoefficients1248 ?_
  decide +kernel

private def bmvState1152 : BMVTerms :=
  [(-11916, bmvClass5), (-8716, bmvClass44), (-1506, bmvClass43), (-25323, bmvClass42),
   (3576, bmvClass41), (20760, bmvClass40), (-15624, bmvClass14), (-14886, bmvClass54),
   (-22820, bmvClass68), (-69168, bmvClass67), (-30708, bmvClass66), (-38508, bmvClass22),
   (14162, bmvClass59), (-83256, bmvClass71), (688368, bmvClass72), (-28731, bmvClass29),
   (6924, bmvClass63), (-5958, bmvClass35), (-12726, bmvClass10), (-12726, bmvClass50),
   (359, bmvClass19), (-11403, bmvClass49), (-9575, bmvClass48), (-17028, bmvClass27),
   (-9183, bmvClass47), (-9575, bmvClass46), (-12552, bmvClass45), (-10632, bmvClass34),
   (-12726, bmvClass11), (-12726, bmvClass51), (-1549, bmvClass20), (-11403, bmvClass56),
   (-11483, bmvClass57), (-8712, bmvClass28), (-9543, bmvClass55), (-18755, bmvClass69),
   (-22476, bmvClass62), (1743, bmvClass38), (15009, bmvClass37), (35976, bmvClass36),
   (-7848, bmvClass12), (-7848, bmvClass52), (3707, bmvClass21), (-17532, bmvClass61),
   (-19476, bmvClass58), (16572, bmvClass60), (-90720, bmvClass70), (-21741, bmvClass65),
   (9468, bmvClass64), (18216, bmvClass31), (16233, bmvClass30), (-7020, bmvClass13),
   (-7557, bmvClass53), (-18303, bmvClass23), (-2808, bmvClass0), (-2808, bmvClass9),
   (-2808, bmvClass8), (-6048, bmvClass7), (-5976, bmvClass6), (-2808, bmvClass1),
   (-2808, bmvClass18), (-2808, bmvClass17), (-6048, bmvClass16), (-5976, bmvClass15),
   (-5616, bmvClass39), (-2808, bmvClass2), (-2808, bmvClass26), (-2808, bmvClass25),
   (-6264, bmvClass24), (-5832, bmvClass32), (-6048, bmvClass3), (-6048, bmvClass33),
   (-5976, bmvClass4)]

private theorem bmvCoefficients1152 :
    coefficients (bmvInput.drop 1152) = bmvState1152 := by
  refine bmvCoefficientChunk bmvInput 1152 48 bmvState1200 bmvState1152
    bmvCoefficients1200 ?_
  decide +kernel

private def bmvState1104 : BMVTerms :=
  [(-10818, bmvClass5), (-8356, bmvClass44), (-1146, bmvClass43), (-17547, bmvClass42),
   (-3150, bmvClass41), (-7584, bmvClass40), (-14180, bmvClass14), (-11718, bmvClass54),
   (-22820, bmvClass68), (-69168, bmvClass67), (-30708, bmvClass66), (-17016, bmvClass22),
   (14162, bmvClass59), (-83256, bmvClass71), (688368, bmvClass72), (-15168, bmvClass29),
   (6924, bmvClass63), (-15168, bmvClass35), (-11403, bmvClass10), (-11403, bmvClass50),
   (-9575, bmvClass19), (-11403, bmvClass49), (-9575, bmvClass48), (-12552, bmvClass27),
   (-9183, bmvClass47), (-9575, bmvClass46), (-12552, bmvClass45), (-12432, bmvClass34),
   (-11403, bmvClass11), (-11403, bmvClass51), (-11483, bmvClass20), (-11403, bmvClass56),
   (-11483, bmvClass57), (-12432, bmvClass28), (-9183, bmvClass55), (-11483, bmvClass69),
   (-12432, bmvClass62), (1743, bmvClass38), (15009, bmvClass37), (36768, bmvClass36),
   (-6525, bmvClass12), (-6525, bmvClass52), (-18648, bmvClass21), (-6525, bmvClass61),
   (-18648, bmvClass58), (16572, bmvClass60), (-90720, bmvClass70), (-21741, bmvClass65),
   (9468, bmvClass64), (18216, bmvClass31), (22641, bmvClass30), (-7917, bmvClass13),
   (-7917, bmvClass53), (-5976, bmvClass23), (-2808, bmvClass0), (-2808, bmvClass9),
   (-2808, bmvClass8), (-6048, bmvClass7), (-5976, bmvClass6), (-2808, bmvClass1),
   (-2808, bmvClass18), (-2808, bmvClass17), (-6048, bmvClass16), (-5976, bmvClass15),
   (-5976, bmvClass39), (-2808, bmvClass2), (-2808, bmvClass26), (-2808, bmvClass25),
   (-6048, bmvClass24), (-6048, bmvClass32), (-6048, bmvClass3), (-6048, bmvClass33),
   (-5976, bmvClass4)]

private theorem bmvCoefficients1104 :
    coefficients (bmvInput.drop 1104) = bmvState1104 := by
  refine bmvCoefficientChunk bmvInput 1104 48 bmvState1152 bmvState1104
    bmvCoefficients1152 ?_
  decide +kernel

private def bmvState1056 : BMVTerms :=
  [(-10818, bmvClass5), (-10818, bmvClass44), (-10818, bmvClass43), (-10080, bmvClass42),
   (-12432, bmvClass41), (-7584, bmvClass40), (-14180, bmvClass14), (-14180, bmvClass54),
   (-14180, bmvClass68), (-10080, bmvClass67), (-7584, bmvClass66), (-13992, bmvClass22),
   (-13992, bmvClass59), (-10080, bmvClass71), (715680, bmvClass72), (-12624, bmvClass29),
   (-12624, bmvClass63), (-15168, bmvClass35), (-11403, bmvClass10), (-11403, bmvClass50),
   (-9575, bmvClass19), (-11403, bmvClass49), (-9575, bmvClass48), (-12552, bmvClass27),
   (-10080, bmvClass47), (-9575, bmvClass46), (-12552, bmvClass45), (-12432, bmvClass34),
   (-11403, bmvClass11), (-11403, bmvClass51), (-11483, bmvClass20), (-11403, bmvClass56),
   (-11483, bmvClass57), (-12432, bmvClass28), (-10080, bmvClass55), (-10080, bmvClass69),
   (-12432, bmvClass62), (-5976, bmvClass38), (-10080, bmvClass37), (-10080, bmvClass36),
   (-6525, bmvClass12), (-6525, bmvClass52), (-18648, bmvClass21), (-6525, bmvClass61),
   (-18648, bmvClass58), (-10080, bmvClass60), (-10080, bmvClass70), (-7917, bmvClass65),
   (-10080, bmvClass64), (-10080, bmvClass31), (-10080, bmvClass30), (-7917, bmvClass13),
   (-7917, bmvClass53), (-10080, bmvClass23), (-2808, bmvClass0), (-2808, bmvClass9),
   (-2808, bmvClass8), (-10080, bmvClass7), (-10080, bmvClass6), (-2808, bmvClass1),
   (-2808, bmvClass18), (-2808, bmvClass17), (-10080, bmvClass16), (-10080, bmvClass15),
   (-5976, bmvClass39), (-2808, bmvClass2), (-2808, bmvClass26), (-2808, bmvClass25),
   (-10080, bmvClass24), (-6048, bmvClass32), (-6048, bmvClass3), (-6048, bmvClass33),
   (-5976, bmvClass4)]

private theorem bmvCoefficients1056 :
    coefficients (bmvInput.drop 1056) = bmvState1056 := by
  refine bmvCoefficientChunk bmvInput 1056 48 bmvState1104 bmvState1056
    bmvCoefficients1104 ?_
  decide +kernel

private def bmvState1008 : BMVTerms :=
  [(-10818, bmvClass5), (-10080, bmvClass44), (-10080, bmvClass43), (-10080, bmvClass42),
   (-10080, bmvClass41), (-5040, bmvClass40), (-10080, bmvClass14), (-10080, bmvClass54),
   (-10080, bmvClass68), (-10080, bmvClass67), (-5040, bmvClass66), (-10080, bmvClass22),
   (-10080, bmvClass59), (-10080, bmvClass71), (715680, bmvClass72), (-10080, bmvClass29),
   (-10080, bmvClass63), (-10080, bmvClass35), (-10080, bmvClass10), (-10080, bmvClass50),
   (-10080, bmvClass19), (-10080, bmvClass49), (-10080, bmvClass48), (-10080, bmvClass27),
   (-10080, bmvClass47), (-10080, bmvClass46), (-10080, bmvClass45), (-10080, bmvClass34),
   (-10080, bmvClass11), (-10080, bmvClass51), (-10080, bmvClass20), (-10080, bmvClass56),
   (-10080, bmvClass57), (-10080, bmvClass28), (-10080, bmvClass55), (-10080, bmvClass69),
   (-10080, bmvClass62), (-10080, bmvClass38), (-10080, bmvClass37), (-10080, bmvClass36),
   (-10080, bmvClass12), (-10080, bmvClass52), (-10080, bmvClass21), (-10080, bmvClass61),
   (-10080, bmvClass58), (-10080, bmvClass60), (-10080, bmvClass70), (-10080, bmvClass65),
   (-10080, bmvClass64), (-10080, bmvClass31), (-10080, bmvClass30), (-10080, bmvClass13),
   (-10080, bmvClass53), (-10080, bmvClass23), (-2808, bmvClass0), (-10080, bmvClass9),
   (-10080, bmvClass8), (-10080, bmvClass7), (-10080, bmvClass6), (-2808, bmvClass1),
   (-10080, bmvClass18), (-10080, bmvClass17), (-10080, bmvClass16), (-10080, bmvClass15),
   (-10080, bmvClass39), (-2808, bmvClass2), (-10080, bmvClass26), (-10080, bmvClass25),
   (-10080, bmvClass24), (-10080, bmvClass32), (-6048, bmvClass3), (-10080, bmvClass33),
   (-5976, bmvClass4)]

private theorem bmvCoefficients1008 :
    coefficients (bmvInput.drop 1008) = bmvState1008 := by
  refine bmvCoefficientChunk bmvInput 1008 48 bmvState1056 bmvState1008
    bmvCoefficients1056 ?_
  decide +kernel

private def bmvState960 : BMVTerms :=
  [(-9360, bmvClass5), (-10080, bmvClass44), (-10080, bmvClass43), (-10080, bmvClass42),
   (-10080, bmvClass41), (-5040, bmvClass40), (-9360, bmvClass14), (-10080, bmvClass54),
   (-10080, bmvClass68), (-10080, bmvClass67), (-5040, bmvClass66), (-9360, bmvClass22),
   (-10080, bmvClass59), (-10080, bmvClass71), (-5040, bmvClass72), (-9360, bmvClass29),
   (-10080, bmvClass63), (-9360, bmvClass35), (-9360, bmvClass10), (-10080, bmvClass50),
   (-9360, bmvClass19), (-10080, bmvClass49), (-10080, bmvClass48), (-9360, bmvClass27),
   (-10080, bmvClass47), (-10080, bmvClass46), (-10080, bmvClass45), (-9360, bmvClass34),
   (-9360, bmvClass11), (-10080, bmvClass51), (-9360, bmvClass20), (-10080, bmvClass56),
   (-10080, bmvClass57), (-9360, bmvClass28), (-10080, bmvClass55), (-10080, bmvClass69),
   (-10080, bmvClass62), (-10080, bmvClass38), (-10080, bmvClass37), (-9360, bmvClass36),
   (-9360, bmvClass12), (-10080, bmvClass52), (-9360, bmvClass21), (-10080, bmvClass61),
   (-10080, bmvClass58), (-10080, bmvClass60), (-10080, bmvClass70), (-10080, bmvClass65),
   (-10080, bmvClass64), (-9360, bmvClass31), (-9360, bmvClass30), (-9360, bmvClass13),
   (-10080, bmvClass53), (-9360, bmvClass23), (-8640, bmvClass0), (-9360, bmvClass9),
   (-9360, bmvClass8), (-9360, bmvClass7), (-9360, bmvClass6), (-8640, bmvClass1),
   (-9360, bmvClass18), (-9360, bmvClass17), (-9360, bmvClass16), (-9360, bmvClass15),
   (-10080, bmvClass39), (-8640, bmvClass2), (-9360, bmvClass26), (-9360, bmvClass25),
   (-9360, bmvClass24), (-9360, bmvClass32), (-8640, bmvClass3), (-9360, bmvClass33),
   (-9360, bmvClass4)]

private theorem bmvCoefficients960 :
    coefficients (bmvInput.drop 960) = bmvState960 := by
  refine bmvCoefficientChunk bmvInput 960 48 bmvState1008 bmvState960
    bmvCoefficients1008 ?_
  decide +kernel

private def bmvState912 : BMVTerms :=
  [(-8640, bmvClass5), (-8640, bmvClass44), (-9360, bmvClass43), (-9360, bmvClass42),
   (-9360, bmvClass41), (-4320, bmvClass40), (-9360, bmvClass14), (-9360, bmvClass54),
   (-10080, bmvClass68), (-10080, bmvClass67), (-5040, bmvClass66), (-9360, bmvClass22),
   (-9360, bmvClass59), (-10080, bmvClass71), (-5040, bmvClass72), (-9360, bmvClass29),
   (-10080, bmvClass63), (-9360, bmvClass35), (-7920, bmvClass10), (-7920, bmvClass50),
   (-8640, bmvClass19), (-8640, bmvClass49), (-8640, bmvClass48), (-8640, bmvClass27),
   (-8640, bmvClass47), (-9360, bmvClass46), (-9360, bmvClass45), (-8640, bmvClass34),
   (-8640, bmvClass11), (-8640, bmvClass51), (-9360, bmvClass20), (-9360, bmvClass56),
   (-9360, bmvClass57), (-9360, bmvClass28), (-9360, bmvClass55), (-10080, bmvClass69),
   (-10080, bmvClass62), (-9360, bmvClass38), (-9360, bmvClass37), (-9360, bmvClass36),
   (-9360, bmvClass12), (-9360, bmvClass52), (-9360, bmvClass21), (-10080, bmvClass61),
   (-9360, bmvClass58), (-10080, bmvClass60), (-10080, bmvClass70), (-10080, bmvClass65),
   (-10080, bmvClass64), (-9360, bmvClass31), (-9360, bmvClass30), (-9360, bmvClass13),
   (-9360, bmvClass53), (-9360, bmvClass23), (-7920, bmvClass0), (-7920, bmvClass9),
   (-8640, bmvClass8), (-8640, bmvClass7), (-8640, bmvClass6), (-8640, bmvClass1),
   (-8640, bmvClass18), (-9360, bmvClass17), (-9360, bmvClass16), (-9360, bmvClass15),
   (-8640, bmvClass39), (-8640, bmvClass2), (-8640, bmvClass26), (-9360, bmvClass25),
   (-9360, bmvClass24), (-9360, bmvClass32), (-8640, bmvClass3), (-8640, bmvClass33),
   (-8640, bmvClass4)]

private theorem bmvCoefficients912 :
    coefficients (bmvInput.drop 912) = bmvState912 := by
  refine bmvCoefficientChunk bmvInput 912 48 bmvState960 bmvState912
    bmvCoefficients960 ?_
  decide +kernel

private def bmvState864 : BMVTerms :=
  [(-8640, bmvClass5), (-8640, bmvClass44), (-8640, bmvClass43), (-9360, bmvClass42),
   (-8640, bmvClass41), (-4320, bmvClass40), (-8640, bmvClass14), (-8640, bmvClass54),
   (-8640, bmvClass68), (-9360, bmvClass67), (-4320, bmvClass66), (-9360, bmvClass22),
   (-9360, bmvClass59), (-10080, bmvClass71), (-5040, bmvClass72), (-9360, bmvClass29),
   (-9360, bmvClass63), (-8640, bmvClass35), (-7920, bmvClass10), (-7920, bmvClass50),
   (-7920, bmvClass19), (-7920, bmvClass49), (-7920, bmvClass48), (-8640, bmvClass27),
   (-8640, bmvClass47), (-8640, bmvClass46), (-8640, bmvClass45), (-8640, bmvClass34),
   (-7920, bmvClass11), (-7920, bmvClass51), (-8640, bmvClass20), (-7920, bmvClass56),
   (-7920, bmvClass57), (-8640, bmvClass28), (-8640, bmvClass55), (-8640, bmvClass69),
   (-8640, bmvClass62), (-8640, bmvClass38), (-9360, bmvClass37), (-9360, bmvClass36),
   (-8640, bmvClass12), (-8640, bmvClass52), (-9360, bmvClass21), (-8640, bmvClass61),
   (-9360, bmvClass58), (-9360, bmvClass60), (-10080, bmvClass70), (-8640, bmvClass65),
   (-9360, bmvClass64), (-9360, bmvClass31), (-9360, bmvClass30), (-8640, bmvClass13),
   (-8640, bmvClass53), (-9360, bmvClass23), (-7920, bmvClass0), (-7920, bmvClass9),
   (-7920, bmvClass8), (-8640, bmvClass7), (-8640, bmvClass6), (-7920, bmvClass1),
   (-7920, bmvClass18), (-7920, bmvClass17), (-8640, bmvClass16), (-8640, bmvClass15),
   (-8640, bmvClass39), (-8640, bmvClass2), (-8640, bmvClass26), (-8640, bmvClass25),
   (-9360, bmvClass24), (-8640, bmvClass32), (-8640, bmvClass3), (-8640, bmvClass33),
   (-8640, bmvClass4)]

private theorem bmvCoefficients864 :
    coefficients (bmvInput.drop 864) = bmvState864 := by
  refine bmvCoefficientChunk bmvInput 864 48 bmvState912 bmvState864
    bmvCoefficients912 ?_
  decide +kernel

private def bmvState816 : BMVTerms :=
  [(-8640, bmvClass5), (-8640, bmvClass44), (-7920, bmvClass43), (-7920, bmvClass42),
   (-8640, bmvClass41), (-4320, bmvClass40), (-8640, bmvClass14), (-8640, bmvClass54),
   (-7920, bmvClass68), (-7920, bmvClass67), (-4320, bmvClass66), (-8640, bmvClass22),
   (-8640, bmvClass59), (-7920, bmvClass71), (-3600, bmvClass72), (-8640, bmvClass29),
   (-8640, bmvClass63), (-8640, bmvClass35), (-7920, bmvClass10), (-7920, bmvClass50),
   (-7920, bmvClass19), (-7920, bmvClass49), (-7920, bmvClass48), (-7920, bmvClass27),
   (-7920, bmvClass47), (-7920, bmvClass46), (-7920, bmvClass45), (-8640, bmvClass34),
   (-7920, bmvClass11), (-7920, bmvClass51), (-7920, bmvClass20), (-7920, bmvClass56),
   (-7920, bmvClass57), (-7920, bmvClass28), (-7920, bmvClass55), (-7920, bmvClass69),
   (-7920, bmvClass62), (-8640, bmvClass38), (-8640, bmvClass37), (-8640, bmvClass36),
   (-7920, bmvClass12), (-7920, bmvClass52), (-7920, bmvClass21), (-7920, bmvClass61),
   (-7920, bmvClass58), (-7920, bmvClass60), (-7920, bmvClass70), (-8640, bmvClass65),
   (-8640, bmvClass64), (-8640, bmvClass31), (-9360, bmvClass30), (-8640, bmvClass13),
   (-8640, bmvClass53), (-8640, bmvClass23), (-7920, bmvClass0), (-7920, bmvClass9),
   (-7920, bmvClass8), (-7920, bmvClass7), (-8640, bmvClass6), (-7920, bmvClass1),
   (-7920, bmvClass18), (-7920, bmvClass17), (-7920, bmvClass16), (-8640, bmvClass15),
   (-8640, bmvClass39), (-7920, bmvClass2), (-7920, bmvClass26), (-7920, bmvClass25),
   (-7920, bmvClass24), (-8640, bmvClass32), (-8640, bmvClass3), (-8640, bmvClass33),
   (-8640, bmvClass4)]

private theorem bmvCoefficients816 :
    coefficients (bmvInput.drop 816) = bmvState816 := by
  refine bmvCoefficientChunk bmvInput 816 48 bmvState864 bmvState816
    bmvCoefficients864 ?_
  decide +kernel

private def bmvState768 : BMVTerms :=
  [(-7920, bmvClass5), (-7920, bmvClass44), (-7920, bmvClass43), (-7920, bmvClass42),
   (-7920, bmvClass41), (-4320, bmvClass40), (-7200, bmvClass14), (-7200, bmvClass54),
   (-7200, bmvClass68), (-7200, bmvClass67), (-3600, bmvClass66), (-7200, bmvClass22),
   (-7200, bmvClass59), (-7200, bmvClass71), (-3600, bmvClass72), (-7920, bmvClass29),
   (-7200, bmvClass63), (-7920, bmvClass35), (-7920, bmvClass10), (-7920, bmvClass50),
   (-7920, bmvClass19), (-7920, bmvClass49), (-7920, bmvClass48), (-7920, bmvClass27),
   (-7920, bmvClass47), (-7920, bmvClass46), (-7920, bmvClass45), (-7920, bmvClass34),
   (-7920, bmvClass11), (-7920, bmvClass51), (-7920, bmvClass20), (-7920, bmvClass56),
   (-7920, bmvClass57), (-7920, bmvClass28), (-7920, bmvClass55), (-7920, bmvClass69),
   (-7920, bmvClass62), (-7200, bmvClass38), (-7200, bmvClass37), (-7200, bmvClass36),
   (-7920, bmvClass12), (-7920, bmvClass52), (-7920, bmvClass21), (-7920, bmvClass61),
   (-7920, bmvClass58), (-7200, bmvClass60), (-7200, bmvClass70), (-7200, bmvClass65),
   (-7200, bmvClass64), (-7200, bmvClass31), (-7200, bmvClass30), (-7920, bmvClass13),
   (-7920, bmvClass53), (-7200, bmvClass23), (-7920, bmvClass0), (-7920, bmvClass9),
   (-7920, bmvClass8), (-7920, bmvClass7), (-7920, bmvClass6), (-7920, bmvClass1),
   (-7920, bmvClass18), (-7920, bmvClass17), (-7920, bmvClass16), (-7920, bmvClass15),
   (-7920, bmvClass39), (-7920, bmvClass2), (-7920, bmvClass26), (-7920, bmvClass25),
   (-7920, bmvClass24), (-7920, bmvClass32), (-7920, bmvClass3), (-7920, bmvClass33),
   (-7920, bmvClass4)]

private theorem bmvCoefficients768 :
    coefficients (bmvInput.drop 768) = bmvState768 := by
  refine bmvCoefficientChunk bmvInput 768 48 bmvState816 bmvState768
    bmvCoefficients816 ?_
  decide +kernel

private def bmvState720 : BMVTerms :=
  [(-7200, bmvClass5), (-7200, bmvClass44), (-7200, bmvClass43), (-7200, bmvClass42),
   (-7200, bmvClass41), (-3600, bmvClass40), (-7200, bmvClass14), (-7200, bmvClass54),
   (-7200, bmvClass68), (-7200, bmvClass67), (-3600, bmvClass66), (-7200, bmvClass22),
   (-7200, bmvClass59), (-7200, bmvClass71), (-3600, bmvClass72), (-7200, bmvClass29),
   (-7200, bmvClass63), (-7200, bmvClass35), (-7920, bmvClass10), (-7200, bmvClass50),
   (-7200, bmvClass19), (-7200, bmvClass49), (-7200, bmvClass48), (-7200, bmvClass27),
   (-7200, bmvClass47), (-7200, bmvClass46), (-7200, bmvClass45), (-7200, bmvClass34),
   (-7200, bmvClass11), (-7200, bmvClass51), (-7200, bmvClass20), (-7200, bmvClass56),
   (-7200, bmvClass57), (-7200, bmvClass28), (-7200, bmvClass55), (-7200, bmvClass69),
   (-7200, bmvClass62), (-7200, bmvClass38), (-7200, bmvClass37), (-7200, bmvClass36),
   (-7200, bmvClass12), (-7200, bmvClass52), (-7200, bmvClass21), (-7200, bmvClass61),
   (-7200, bmvClass58), (-7200, bmvClass60), (-7200, bmvClass70), (-7200, bmvClass65),
   (-7200, bmvClass64), (-7200, bmvClass31), (-7200, bmvClass30), (-7200, bmvClass13),
   (-7200, bmvClass53), (-7200, bmvClass23), (-7920, bmvClass0), (-7920, bmvClass9),
   (-7920, bmvClass8), (-7200, bmvClass7), (-7200, bmvClass6), (-7920, bmvClass1),
   (-7200, bmvClass18), (-7200, bmvClass17), (-7200, bmvClass16), (-7200, bmvClass15),
   (-7200, bmvClass39), (-7200, bmvClass2), (-7200, bmvClass26), (-7200, bmvClass25),
   (-7200, bmvClass24), (-7200, bmvClass32), (-7200, bmvClass3), (-7200, bmvClass33),
   (-7200, bmvClass4)]

private theorem bmvCoefficients720 :
    coefficients (bmvInput.drop 720) = bmvState720 := by
  refine bmvCoefficientChunk bmvInput 720 48 bmvState768 bmvState720
    bmvCoefficients768 ?_
  decide +kernel

private def bmvState672 : BMVTerms :=
  [(-6480, bmvClass5), (-7200, bmvClass44), (-7200, bmvClass43), (-6480, bmvClass42),
   (-6480, bmvClass41), (-2880, bmvClass40), (-6480, bmvClass14), (-7200, bmvClass54),
   (-7200, bmvClass68), (-7200, bmvClass67), (-3600, bmvClass66), (-6480, bmvClass22),
   (-7200, bmvClass59), (-7200, bmvClass71), (-3600, bmvClass72), (-6480, bmvClass29),
   (-7200, bmvClass63), (-6480, bmvClass35), (-6480, bmvClass10), (-7200, bmvClass50),
   (-6480, bmvClass19), (-7200, bmvClass49), (-7200, bmvClass48), (-6480, bmvClass27),
   (-7200, bmvClass47), (-7200, bmvClass46), (-7200, bmvClass45), (-6480, bmvClass34),
   (-6480, bmvClass11), (-7200, bmvClass51), (-6480, bmvClass20), (-7200, bmvClass56),
   (-7200, bmvClass57), (-6480, bmvClass28), (-7200, bmvClass55), (-7200, bmvClass69),
   (-7200, bmvClass62), (-6480, bmvClass38), (-6480, bmvClass37), (-6480, bmvClass36),
   (-6480, bmvClass12), (-7200, bmvClass52), (-6480, bmvClass21), (-7200, bmvClass61),
   (-7200, bmvClass58), (-7200, bmvClass60), (-7200, bmvClass70), (-7200, bmvClass65),
   (-7200, bmvClass64), (-6480, bmvClass31), (-6480, bmvClass30), (-6480, bmvClass13),
   (-7200, bmvClass53), (-6480, bmvClass23), (-6480, bmvClass0), (-6480, bmvClass9),
   (-6480, bmvClass8), (-6480, bmvClass7), (-6480, bmvClass6), (-6480, bmvClass1),
   (-6480, bmvClass18), (-6480, bmvClass17), (-6480, bmvClass16), (-6480, bmvClass15),
   (-6480, bmvClass39), (-6480, bmvClass2), (-6480, bmvClass26), (-6480, bmvClass25),
   (-6480, bmvClass24), (-6480, bmvClass32), (-6480, bmvClass3), (-6480, bmvClass33),
   (-6480, bmvClass4)]

private theorem bmvCoefficients672 :
    coefficients (bmvInput.drop 672) = bmvState672 := by
  refine bmvCoefficientChunk bmvInput 672 48 bmvState720 bmvState672
    bmvCoefficients720 ?_
  decide +kernel

private def bmvState624 : BMVTerms :=
  [(-6480, bmvClass5), (-5760, bmvClass44), (-6480, bmvClass43), (-6480, bmvClass42),
   (-5760, bmvClass41), (-2880, bmvClass40), (-6480, bmvClass14), (-5760, bmvClass54),
   (-6480, bmvClass68), (-6480, bmvClass67), (-2880, bmvClass66), (-6480, bmvClass22),
   (-6480, bmvClass59), (-7200, bmvClass71), (-3600, bmvClass72), (-6480, bmvClass29),
   (-6480, bmvClass63), (-5760, bmvClass35), (-5760, bmvClass10), (-5040, bmvClass50),
   (-5760, bmvClass19), (-5760, bmvClass49), (-5760, bmvClass48), (-5760, bmvClass27),
   (-5760, bmvClass47), (-6480, bmvClass46), (-5760, bmvClass45), (-5760, bmvClass34),
   (-6480, bmvClass11), (-5760, bmvClass51), (-6480, bmvClass20), (-6480, bmvClass56),
   (-6480, bmvClass57), (-6480, bmvClass28), (-6480, bmvClass55), (-7200, bmvClass69),
   (-6480, bmvClass62), (-6480, bmvClass38), (-6480, bmvClass37), (-6480, bmvClass36),
   (-6480, bmvClass12), (-5760, bmvClass52), (-6480, bmvClass21), (-6480, bmvClass61),
   (-6480, bmvClass58), (-6480, bmvClass60), (-7200, bmvClass70), (-6480, bmvClass65),
   (-6480, bmvClass64), (-6480, bmvClass31), (-6480, bmvClass30), (-6480, bmvClass13),
   (-5760, bmvClass53), (-6480, bmvClass23), (-6480, bmvClass0), (-5760, bmvClass9),
   (-6480, bmvClass8), (-6480, bmvClass7), (-6480, bmvClass6), (-6480, bmvClass1),
   (-5760, bmvClass18), (-6480, bmvClass17), (-6480, bmvClass16), (-6480, bmvClass15),
   (-5760, bmvClass39), (-6480, bmvClass2), (-5760, bmvClass26), (-6480, bmvClass25),
   (-6480, bmvClass24), (-6480, bmvClass32), (-6480, bmvClass3), (-5760, bmvClass33),
   (-6480, bmvClass4)]

private theorem bmvCoefficients624 :
    coefficients (bmvInput.drop 624) = bmvState624 := by
  refine bmvCoefficientChunk bmvInput 624 48 bmvState672 bmvState624
    bmvCoefficients672 ?_
  decide +kernel

private def bmvState576 : BMVTerms :=
  [(-6480, bmvClass5), (-5760, bmvClass44), (-5760, bmvClass43), (-5760, bmvClass42),
   (-5760, bmvClass41), (-2880, bmvClass40), (-6480, bmvClass14), (-5760, bmvClass54),
   (-5760, bmvClass68), (-5760, bmvClass67), (-2880, bmvClass66), (-6480, bmvClass22),
   (-5760, bmvClass59), (-5760, bmvClass71), (-2880, bmvClass72), (-5760, bmvClass29),
   (-5760, bmvClass63), (-5760, bmvClass35), (-5760, bmvClass10), (-5040, bmvClass50),
   (-5760, bmvClass19), (-5040, bmvClass49), (-5040, bmvClass48), (-5760, bmvClass27),
   (-5760, bmvClass47), (-5040, bmvClass46), (-5760, bmvClass45), (-5760, bmvClass34),
   (-5760, bmvClass11), (-5040, bmvClass51), (-5760, bmvClass20), (-5040, bmvClass56),
   (-5040, bmvClass57), (-5760, bmvClass28), (-5760, bmvClass55), (-5040, bmvClass69),
   (-5760, bmvClass62), (-5760, bmvClass38), (-6480, bmvClass37), (-5760, bmvClass36),
   (-5760, bmvClass12), (-5040, bmvClass52), (-5760, bmvClass21), (-5040, bmvClass61),
   (-5040, bmvClass58), (-5760, bmvClass60), (-5040, bmvClass70), (-5760, bmvClass65),
   (-6480, bmvClass64), (-6480, bmvClass31), (-6480, bmvClass30), (-6480, bmvClass13),
   (-5760, bmvClass53), (-6480, bmvClass23), (-6480, bmvClass0), (-5760, bmvClass9),
   (-5760, bmvClass8), (-5760, bmvClass7), (-6480, bmvClass6), (-6480, bmvClass1),
   (-5760, bmvClass18), (-5760, bmvClass17), (-5760, bmvClass16), (-6480, bmvClass15),
   (-5760, bmvClass39), (-6480, bmvClass2), (-5760, bmvClass26), (-5760, bmvClass25),
   (-5760, bmvClass24), (-5760, bmvClass32), (-6480, bmvClass3), (-5760, bmvClass33),
   (-6480, bmvClass4)]

private theorem bmvCoefficients576 :
    coefficients (bmvInput.drop 576) = bmvState576 := by
  refine bmvCoefficientChunk bmvInput 576 48 bmvState624 bmvState576
    bmvCoefficients624 ?_
  decide +kernel

private def bmvState528 : BMVTerms :=
  [(-5760, bmvClass5), (-5040, bmvClass44), (-5040, bmvClass43), (-5040, bmvClass42),
   (-5040, bmvClass41), (-2880, bmvClass40), (-5040, bmvClass14), (-4320, bmvClass54),
   (-4320, bmvClass68), (-4320, bmvClass67), (-2160, bmvClass66), (-5760, bmvClass22),
   (-4320, bmvClass59), (-4320, bmvClass71), (-2160, bmvClass72), (-5760, bmvClass29),
   (-4320, bmvClass63), (-5760, bmvClass35), (-5760, bmvClass10), (-5040, bmvClass50),
   (-5760, bmvClass19), (-5040, bmvClass49), (-5040, bmvClass48), (-5760, bmvClass27),
   (-5040, bmvClass47), (-5040, bmvClass46), (-5040, bmvClass45), (-5760, bmvClass34),
   (-5760, bmvClass11), (-5040, bmvClass51), (-5760, bmvClass20), (-5040, bmvClass56),
   (-5040, bmvClass57), (-5760, bmvClass28), (-5040, bmvClass55), (-5040, bmvClass69),
   (-5040, bmvClass62), (-5040, bmvClass38), (-5040, bmvClass37), (-5040, bmvClass36),
   (-5760, bmvClass12), (-5040, bmvClass52), (-5760, bmvClass21), (-5040, bmvClass61),
   (-5040, bmvClass58), (-4320, bmvClass60), (-4320, bmvClass70), (-4320, bmvClass65),
   (-4320, bmvClass64), (-5040, bmvClass31), (-5040, bmvClass30), (-5760, bmvClass13),
   (-5040, bmvClass53), (-5040, bmvClass23), (-6480, bmvClass0), (-5760, bmvClass9),
   (-5760, bmvClass8), (-5760, bmvClass7), (-5760, bmvClass6), (-6480, bmvClass1),
   (-5760, bmvClass18), (-5760, bmvClass17), (-5760, bmvClass16), (-5760, bmvClass15),
   (-5760, bmvClass39), (-6480, bmvClass2), (-5760, bmvClass26), (-5760, bmvClass25),
   (-5760, bmvClass24), (-5760, bmvClass32), (-6480, bmvClass3), (-5760, bmvClass33),
   (-6480, bmvClass4)]

private theorem bmvCoefficients528 :
    coefficients (bmvInput.drop 528) = bmvState528 := by
  refine bmvCoefficientChunk bmvInput 528 48 bmvState576 bmvState528
    bmvCoefficients576 ?_
  decide +kernel

private def bmvState480 : BMVTerms :=
  [(-5040, bmvClass5), (-5040, bmvClass44), (-5040, bmvClass43), (-5040, bmvClass42),
   (-5040, bmvClass41), (-2880, bmvClass40), (-4320, bmvClass14), (-4320, bmvClass54),
   (-4320, bmvClass68), (-4320, bmvClass67), (-2160, bmvClass66), (-5040, bmvClass22),
   (-4320, bmvClass59), (-4320, bmvClass71), (-2160, bmvClass72), (-5040, bmvClass29),
   (-4320, bmvClass63), (-5040, bmvClass35), (-5040, bmvClass10), (-5040, bmvClass50),
   (-5760, bmvClass19), (-5040, bmvClass49), (-5040, bmvClass48), (-5760, bmvClass27),
   (-5040, bmvClass47), (-5040, bmvClass46), (-5040, bmvClass45), (-5760, bmvClass34),
   (-4320, bmvClass11), (-4320, bmvClass51), (-5040, bmvClass20), (-4320, bmvClass56),
   (-4320, bmvClass57), (-5040, bmvClass28), (-4320, bmvClass55), (-4320, bmvClass69),
   (-4320, bmvClass62), (-5040, bmvClass38), (-5040, bmvClass37), (-5040, bmvClass36),
   (-4320, bmvClass12), (-4320, bmvClass52), (-5040, bmvClass21), (-4320, bmvClass61),
   (-4320, bmvClass58), (-4320, bmvClass60), (-4320, bmvClass70), (-4320, bmvClass65),
   (-4320, bmvClass64), (-5040, bmvClass31), (-5040, bmvClass30), (-4320, bmvClass13),
   (-4320, bmvClass53), (-5040, bmvClass23), (-5760, bmvClass0), (-5760, bmvClass9),
   (-5040, bmvClass8), (-5040, bmvClass7), (-5040, bmvClass6), (-5040, bmvClass1),
   (-5040, bmvClass18), (-5040, bmvClass17), (-5040, bmvClass16), (-4320, bmvClass15),
   (-5040, bmvClass39), (-5040, bmvClass2), (-5040, bmvClass26), (-5040, bmvClass25),
   (-5040, bmvClass24), (-5040, bmvClass32), (-5040, bmvClass3), (-5040, bmvClass33),
   (-5040, bmvClass4)]

private theorem bmvCoefficients480 :
    coefficients (bmvInput.drop 480) = bmvState480 := by
  refine bmvCoefficientChunk bmvInput 480 48 bmvState528 bmvState480
    bmvCoefficients528 ?_
  decide +kernel

private def bmvState432 : BMVTerms :=
  [(-5040, bmvClass5), (-4320, bmvClass44), (-4320, bmvClass43), (-4320, bmvClass42),
   (-4320, bmvClass41), (-2160, bmvClass40), (-4320, bmvClass14), (-3600, bmvClass54),
   (-4320, bmvClass68), (-4320, bmvClass67), (-2160, bmvClass66), (-4320, bmvClass22),
   (-4320, bmvClass59), (-4320, bmvClass71), (-2160, bmvClass72), (-4320, bmvClass29),
   (-4320, bmvClass63), (-4320, bmvClass35), (-5040, bmvClass10), (-4320, bmvClass50),
   (-4320, bmvClass19), (-4320, bmvClass49), (-3600, bmvClass48), (-4320, bmvClass27),
   (-4320, bmvClass47), (-4320, bmvClass46), (-4320, bmvClass45), (-4320, bmvClass34),
   (-4320, bmvClass11), (-3600, bmvClass51), (-4320, bmvClass20), (-3600, bmvClass56),
   (-3600, bmvClass57), (-4320, bmvClass28), (-3600, bmvClass55), (-4320, bmvClass69),
   (-4320, bmvClass62), (-4320, bmvClass38), (-4320, bmvClass37), (-4320, bmvClass36),
   (-4320, bmvClass12), (-3600, bmvClass52), (-4320, bmvClass21), (-4320, bmvClass61),
   (-3600, bmvClass58), (-4320, bmvClass60), (-4320, bmvClass70), (-4320, bmvClass65),
   (-4320, bmvClass64), (-4320, bmvClass31), (-4320, bmvClass30), (-4320, bmvClass13),
   (-3600, bmvClass53), (-4320, bmvClass23), (-5760, bmvClass0), (-5040, bmvClass9),
   (-5040, bmvClass8), (-5040, bmvClass7), (-5040, bmvClass6), (-5040, bmvClass1),
   (-4320, bmvClass18), (-4320, bmvClass17), (-4320, bmvClass16), (-4320, bmvClass15),
   (-4320, bmvClass39), (-5040, bmvClass2), (-4320, bmvClass26), (-4320, bmvClass25),
   (-4320, bmvClass24), (-4320, bmvClass32), (-5040, bmvClass3), (-4320, bmvClass33),
   (-5040, bmvClass4)]

private theorem bmvCoefficients432 :
    coefficients (bmvInput.drop 432) = bmvState432 := by
  refine bmvCoefficientChunk bmvInput 432 48 bmvState480 bmvState432
    bmvCoefficients480 ?_
  decide +kernel

private def bmvState384 : BMVTerms :=
  [(-5040, bmvClass5), (-4320, bmvClass44), (-3600, bmvClass43), (-3600, bmvClass42),
   (-3600, bmvClass41), (-2160, bmvClass40), (-4320, bmvClass14), (-3600, bmvClass54),
   (-2880, bmvClass68), (-2880, bmvClass67), (-1440, bmvClass66), (-4320, bmvClass22),
   (-3600, bmvClass59), (-2880, bmvClass71), (-1440, bmvClass72), (-3600, bmvClass29),
   (-2880, bmvClass63), (-3600, bmvClass35), (-5040, bmvClass10), (-4320, bmvClass50),
   (-4320, bmvClass19), (-3600, bmvClass49), (-3600, bmvClass48), (-4320, bmvClass27),
   (-4320, bmvClass47), (-2880, bmvClass46), (-3600, bmvClass45), (-4320, bmvClass34),
   (-4320, bmvClass11), (-3600, bmvClass51), (-3600, bmvClass20), (-2880, bmvClass56),
   (-2880, bmvClass57), (-3600, bmvClass28), (-3600, bmvClass55), (-2160, bmvClass69),
   (-2880, bmvClass62), (-3600, bmvClass38), (-4320, bmvClass37), (-3600, bmvClass36),
   (-4320, bmvClass12), (-3600, bmvClass52), (-3600, bmvClass21), (-2880, bmvClass61),
   (-2880, bmvClass58), (-3600, bmvClass60), (-2160, bmvClass70), (-2880, bmvClass65),
   (-3600, bmvClass64), (-4320, bmvClass31), (-4320, bmvClass30), (-4320, bmvClass13),
   (-3600, bmvClass53), (-4320, bmvClass23), (-5760, bmvClass0), (-5040, bmvClass9),
   (-4320, bmvClass8), (-4320, bmvClass7), (-5040, bmvClass6), (-5040, bmvClass1),
   (-4320, bmvClass18), (-3600, bmvClass17), (-3600, bmvClass16), (-4320, bmvClass15),
   (-4320, bmvClass39), (-5040, bmvClass2), (-4320, bmvClass26), (-3600, bmvClass25),
   (-4320, bmvClass24), (-3600, bmvClass32), (-5040, bmvClass3), (-4320, bmvClass33),
   (-5040, bmvClass4)]

private theorem bmvCoefficients384 :
    coefficients (bmvInput.drop 384) = bmvState384 := by
  refine bmvCoefficientChunk bmvInput 384 48 bmvState432 bmvState384
    bmvCoefficients432 ?_
  decide +kernel

private def bmvState336 : BMVTerms :=
  [(-4320, bmvClass5), (-3600, bmvClass44), (-2880, bmvClass43), (-2880, bmvClass42),
   (-3600, bmvClass41), (-2160, bmvClass40), (-3600, bmvClass14), (-2880, bmvClass54),
   (-2160, bmvClass68), (-2160, bmvClass67), (-1440, bmvClass66), (-2880, bmvClass22),
   (-2160, bmvClass59), (-1440, bmvClass71), (-720, bmvClass72), (-2880, bmvClass29),
   (-2160, bmvClass63), (-3600, bmvClass35), (-5040, bmvClass10), (-4320, bmvClass50),
   (-4320, bmvClass19), (-3600, bmvClass49), (-3600, bmvClass48), (-4320, bmvClass27),
   (-3600, bmvClass47), (-2880, bmvClass46), (-3600, bmvClass45), (-4320, bmvClass34),
   (-4320, bmvClass11), (-3600, bmvClass51), (-3600, bmvClass20), (-2880, bmvClass56),
   (-2880, bmvClass57), (-3600, bmvClass28), (-2880, bmvClass55), (-2160, bmvClass69),
   (-2880, bmvClass62), (-2880, bmvClass38), (-2880, bmvClass37), (-2880, bmvClass36),
   (-4320, bmvClass12), (-3600, bmvClass52), (-2880, bmvClass21), (-2160, bmvClass61),
   (-2160, bmvClass58), (-2160, bmvClass60), (-1440, bmvClass70), (-2160, bmvClass65),
   (-2160, bmvClass64), (-2880, bmvClass31), (-2880, bmvClass30), (-3600, bmvClass13),
   (-2880, bmvClass53), (-2880, bmvClass23), (-5760, bmvClass0), (-5040, bmvClass9),
   (-4320, bmvClass8), (-4320, bmvClass7), (-4320, bmvClass6), (-5040, bmvClass1),
   (-4320, bmvClass18), (-3600, bmvClass17), (-3600, bmvClass16), (-3600, bmvClass15),
   (-3600, bmvClass39), (-5040, bmvClass2), (-4320, bmvClass26), (-3600, bmvClass25),
   (-2880, bmvClass24), (-2880, bmvClass32), (-5040, bmvClass3), (-3600, bmvClass33),
   (-4320, bmvClass4)]

private theorem bmvCoefficients336 :
    coefficients (bmvInput.drop 336) = bmvState336 := by
  refine bmvCoefficientChunk bmvInput 336 48 bmvState384 bmvState336
    bmvCoefficients384 ?_
  decide +kernel

private def bmvState288 : BMVTerms :=
  [(-3600, bmvClass5), (-2880, bmvClass44), (-2880, bmvClass43), (-2160, bmvClass42),
   (-2880, bmvClass41), (-1440, bmvClass40), (-2880, bmvClass14), (-2880, bmvClass54),
   (-2160, bmvClass68), (-2160, bmvClass67), (-1440, bmvClass66), (-2160, bmvClass22),
   (-2160, bmvClass59), (-1440, bmvClass71), (-720, bmvClass72), (-2160, bmvClass29),
   (-2160, bmvClass63), (-2880, bmvClass35), (-4320, bmvClass10), (-4320, bmvClass50),
   (-3600, bmvClass19), (-3600, bmvClass49), (-3600, bmvClass48), (-2880, bmvClass27),
   (-3600, bmvClass47), (-2880, bmvClass46), (-2880, bmvClass45), (-2880, bmvClass34),
   (-3600, bmvClass11), (-3600, bmvClass51), (-2880, bmvClass20), (-2880, bmvClass56),
   (-2880, bmvClass57), (-2880, bmvClass28), (-2880, bmvClass55), (-2160, bmvClass69),
   (-2880, bmvClass62), (-2880, bmvClass38), (-2160, bmvClass37), (-2160, bmvClass36),
   (-2880, bmvClass12), (-2880, bmvClass52), (-2160, bmvClass21), (-2160, bmvClass61),
   (-2160, bmvClass58), (-2160, bmvClass60), (-1440, bmvClass70), (-2160, bmvClass65),
   (-2160, bmvClass64), (-2160, bmvClass31), (-2160, bmvClass30), (-2880, bmvClass13),
   (-2880, bmvClass53), (-2160, bmvClass23), (-5040, bmvClass0), (-4320, bmvClass9),
   (-4320, bmvClass8), (-3600, bmvClass7), (-3600, bmvClass6), (-4320, bmvClass1),
   (-3600, bmvClass18), (-3600, bmvClass17), (-2880, bmvClass16), (-2880, bmvClass15),
   (-2880, bmvClass39), (-3600, bmvClass2), (-2880, bmvClass26), (-2880, bmvClass25),
   (-2160, bmvClass24), (-2880, bmvClass32), (-3600, bmvClass3), (-2880, bmvClass33),
   (-3600, bmvClass4)]

private theorem bmvCoefficients288 :
    coefficients (bmvInput.drop 288) = bmvState288 := by
  refine bmvCoefficientChunk bmvInput 288 48 bmvState336 bmvState288
    bmvCoefficients336 ?_
  decide +kernel

private def bmvState240 : BMVTerms :=
  [(-3600, bmvClass5), (-2880, bmvClass44), (-2160, bmvClass43), (-1440, bmvClass42),
   (-2160, bmvClass41), (-1440, bmvClass40), (-2880, bmvClass14), (-2160, bmvClass54),
   (-1440, bmvClass68), (-720, bmvClass67), (-720, bmvClass66), (-2160, bmvClass22),
   (-1440, bmvClass59), (-720, bmvClass71), (0, bmvClass72), (-1440, bmvClass29),
   (-720, bmvClass63), (-2160, bmvClass35), (-4320, bmvClass10), (-3600, bmvClass50),
   (-3600, bmvClass19), (-2880, bmvClass49), (-2880, bmvClass48), (-2880, bmvClass27),
   (-2880, bmvClass47), (-2160, bmvClass46), (-2160, bmvClass45), (-2880, bmvClass34),
   (-3600, bmvClass11), (-2880, bmvClass51), (-2880, bmvClass20), (-2160, bmvClass56),
   (-2160, bmvClass57), (-2160, bmvClass28), (-2160, bmvClass55), (-1440, bmvClass69),
   (-1440, bmvClass62), (-2160, bmvClass38), (-1440, bmvClass37), (-1440, bmvClass36),
   (-2880, bmvClass12), (-2160, bmvClass52), (-2160, bmvClass21), (-1440, bmvClass61),
   (-1440, bmvClass58), (-1440, bmvClass60), (-720, bmvClass70), (-1440, bmvClass65),
   (-1440, bmvClass64), (-1440, bmvClass31), (-2160, bmvClass30), (-2880, bmvClass13),
   (-2160, bmvClass53), (-2160, bmvClass23), (-5040, bmvClass0), (-4320, bmvClass9),
   (-3600, bmvClass8), (-2880, bmvClass7), (-3600, bmvClass6), (-4320, bmvClass1),
   (-3600, bmvClass18), (-2880, bmvClass17), (-2160, bmvClass16), (-2880, bmvClass15),
   (-2880, bmvClass39), (-3600, bmvClass2), (-2880, bmvClass26), (-2160, bmvClass25),
   (-1440, bmvClass24), (-2160, bmvClass32), (-3600, bmvClass3), (-2880, bmvClass33),
   (-3600, bmvClass4)]

private theorem bmvCoefficients240 :
    coefficients (bmvInput.drop 240) = bmvState240 := by
  refine bmvCoefficientChunk bmvInput 240 48 bmvState288 bmvState240
    bmvCoefficients288 ?_
  decide +kernel

private def bmvState192 : BMVTerms :=
  [(-2160, bmvClass5), (-2160, bmvClass44), (-1440, bmvClass43), (-1440, bmvClass42),
   (-2160, bmvClass41), (-1440, bmvClass40), (-1440, bmvClass14), (-1440, bmvClass54),
   (-720, bmvClass68), (-720, bmvClass67), (-720, bmvClass66), (-720, bmvClass22),
   (-720, bmvClass59), (0, bmvClass71), (0, bmvClass72), (-1440, bmvClass29),
   (-720, bmvClass63), (-2160, bmvClass35), (-3600, bmvClass10), (-3600, bmvClass50),
   (-2880, bmvClass19), (-2880, bmvClass49), (-2880, bmvClass48), (-2880, bmvClass27),
   (-2160, bmvClass47), (-2160, bmvClass46), (-2160, bmvClass45), (-2880, bmvClass34),
   (-2880, bmvClass11), (-2880, bmvClass51), (-2160, bmvClass20), (-2160, bmvClass56),
   (-2160, bmvClass57), (-2160, bmvClass28), (-1440, bmvClass55), (-1440, bmvClass69),
   (-1440, bmvClass62), (-1440, bmvClass38), (-720, bmvClass37), (-1440, bmvClass36),
   (-2160, bmvClass12), (-2160, bmvClass52), (-1440, bmvClass21), (-1440, bmvClass61),
   (-1440, bmvClass58), (-720, bmvClass60), (-720, bmvClass70), (-720, bmvClass65),
   (0, bmvClass64), (-720, bmvClass31), (-720, bmvClass30), (-1440, bmvClass13),
   (-1440, bmvClass53), (-720, bmvClass23), (-4320, bmvClass0), (-4320, bmvClass9),
   (-3600, bmvClass8), (-2880, bmvClass7), (-2160, bmvClass6), (-3600, bmvClass1),
   (-3600, bmvClass18), (-2880, bmvClass17), (-2160, bmvClass16), (-1440, bmvClass15),
   (-2160, bmvClass39), (-2880, bmvClass2), (-2880, bmvClass26), (-2160, bmvClass25),
   (-1440, bmvClass24), (-1440, bmvClass32), (-2160, bmvClass3), (-2160, bmvClass33),
   (-2160, bmvClass4)]

private theorem bmvCoefficients192 :
    coefficients (bmvInput.drop 192) = bmvState192 := by
  refine bmvCoefficientChunk bmvInput 192 48 bmvState240 bmvState192
    bmvCoefficients240 ?_
  decide +kernel

private def bmvState144 : BMVTerms :=
  [(-2160, bmvClass5), (-1440, bmvClass44), (-1440, bmvClass43), (-720, bmvClass42),
   (-720, bmvClass41), (-720, bmvClass40), (-1440, bmvClass14), (-720, bmvClass54),
   (-720, bmvClass68), (0, bmvClass67), (0, bmvClass66), (-720, bmvClass22),
   (0, bmvClass59), (0, bmvClass71), (0, bmvClass72), (-720, bmvClass29),
   (0, bmvClass63), (-720, bmvClass35), (-3600, bmvClass10), (-2880, bmvClass50),
   (-2880, bmvClass19), (-2160, bmvClass49), (-2160, bmvClass48), (-2160, bmvClass27),
   (-2160, bmvClass47), (-1440, bmvClass46), (-1440, bmvClass45), (-1440, bmvClass34),
   (-2880, bmvClass11), (-2160, bmvClass51), (-2160, bmvClass20), (-1440, bmvClass56),
   (-1440, bmvClass57), (-1440, bmvClass28), (-1440, bmvClass55), (-720, bmvClass69),
   (-720, bmvClass62), (-720, bmvClass38), (-720, bmvClass37), (0, bmvClass36),
   (-2160, bmvClass12), (-1440, bmvClass52), (-1440, bmvClass21), (-720, bmvClass61),
   (-720, bmvClass58), (-720, bmvClass60), (0, bmvClass70), (0, bmvClass65),
   (0, bmvClass64), (-720, bmvClass31), (0, bmvClass30), (-1440, bmvClass13),
   (-720, bmvClass53), (-720, bmvClass23), (-4320, bmvClass0), (-3600, bmvClass9),
   (-2880, bmvClass8), (-2160, bmvClass7), (-2160, bmvClass6), (-3600, bmvClass1),
   (-2880, bmvClass18), (-2160, bmvClass17), (-1440, bmvClass16), (-1440, bmvClass15),
   (-1440, bmvClass39), (-2880, bmvClass2), (-2160, bmvClass26), (-1440, bmvClass25),
   (-1440, bmvClass24), (-720, bmvClass32), (-2160, bmvClass3), (-1440, bmvClass33),
   (-2160, bmvClass4)]

private theorem bmvCoefficients144 :
    coefficients (bmvInput.drop 144) = bmvState144 := by
  refine bmvCoefficientChunk bmvInput 144 48 bmvState192 bmvState144
    bmvCoefficients192 ?_
  decide +kernel

private def bmvState96 : BMVTerms :=
  [(-720, bmvClass5), (-720, bmvClass44), (-720, bmvClass43), (-720, bmvClass42),
   (-720, bmvClass41), (0, bmvClass40), (0, bmvClass14), (0, bmvClass54),
   (0, bmvClass68), (0, bmvClass67), (0, bmvClass66), (0, bmvClass22),
   (0, bmvClass59), (0, bmvClass71), (0, bmvClass72), (0, bmvClass29),
   (0, bmvClass63), (0, bmvClass35), (-2880, bmvClass10), (-2160, bmvClass50),
   (-2160, bmvClass19), (-2160, bmvClass49), (-2160, bmvClass48), (-1440, bmvClass27),
   (-1440, bmvClass47), (-1440, bmvClass46), (-1440, bmvClass45), (-720, bmvClass34),
   (-2160, bmvClass11), (-1440, bmvClass51), (-1440, bmvClass20), (-1440, bmvClass56),
   (-1440, bmvClass57), (-720, bmvClass28), (-720, bmvClass55), (-720, bmvClass69),
   (-720, bmvClass62), (0, bmvClass38), (0, bmvClass37), (0, bmvClass36),
   (-1440, bmvClass12), (-720, bmvClass52), (-720, bmvClass21), (-720, bmvClass61),
   (-720, bmvClass58), (0, bmvClass60), (0, bmvClass70), (0, bmvClass65),
   (0, bmvClass64), (0, bmvClass31), (0, bmvClass30), (-720, bmvClass13),
   (0, bmvClass53), (0, bmvClass23), (-3600, bmvClass0), (-2880, bmvClass9),
   (-2880, bmvClass8), (-2160, bmvClass7), (-1440, bmvClass6), (-2880, bmvClass1),
   (-2160, bmvClass18), (-2160, bmvClass17), (-1440, bmvClass16), (-720, bmvClass15),
   (0, bmvClass39), (-2160, bmvClass2), (-1440, bmvClass26), (-1440, bmvClass25),
   (-720, bmvClass24), (-720, bmvClass32), (-1440, bmvClass3), (-720, bmvClass33),
   (-720, bmvClass4)]

private theorem bmvCoefficients96 :
    coefficients (bmvInput.drop 96) = bmvState96 := by
  refine bmvCoefficientChunk bmvInput 96 48 bmvState144 bmvState96
    bmvCoefficients144 ?_
  decide +kernel

private def bmvState48 : BMVTerms :=
  [(0, bmvClass5), (0, bmvClass44), (0, bmvClass43), (0, bmvClass42),
   (0, bmvClass41), (0, bmvClass40), (0, bmvClass14), (0, bmvClass54),
   (0, bmvClass68), (0, bmvClass67), (0, bmvClass66), (0, bmvClass22),
   (0, bmvClass59), (0, bmvClass71), (0, bmvClass72), (0, bmvClass29),
   (0, bmvClass63), (0, bmvClass35), (-2160, bmvClass10), (-1440, bmvClass50),
   (-1440, bmvClass19), (-1440, bmvClass49), (-1440, bmvClass48), (-720, bmvClass27),
   (-720, bmvClass47), (-720, bmvClass46), (-720, bmvClass45), (0, bmvClass34),
   (-1440, bmvClass11), (-720, bmvClass51), (-720, bmvClass20), (-720, bmvClass56),
   (-720, bmvClass57), (0, bmvClass28), (0, bmvClass55), (0, bmvClass69),
   (0, bmvClass62), (0, bmvClass38), (0, bmvClass37), (0, bmvClass36),
   (-720, bmvClass12), (0, bmvClass52), (0, bmvClass21), (0, bmvClass61),
   (0, bmvClass58), (0, bmvClass60), (0, bmvClass70), (0, bmvClass65),
   (0, bmvClass64), (0, bmvClass31), (0, bmvClass30), (0, bmvClass13),
   (0, bmvClass53), (0, bmvClass23), (-2880, bmvClass0), (-2160, bmvClass9),
   (-2160, bmvClass8), (-1440, bmvClass7), (-720, bmvClass6), (-2160, bmvClass1),
   (-1440, bmvClass18), (-1440, bmvClass17), (-720, bmvClass16), (0, bmvClass15),
   (0, bmvClass39), (-1440, bmvClass2), (-720, bmvClass26), (-720, bmvClass25),
   (0, bmvClass24), (0, bmvClass32), (-720, bmvClass3), (0, bmvClass33),
   (0, bmvClass4)]

private theorem bmvCoefficients48 :
    coefficients (bmvInput.drop 48) = bmvState48 := by
  refine bmvCoefficientChunk bmvInput 48 48 bmvState96 bmvState48
    bmvCoefficients96 ?_
  decide +kernel

private def bmvState0 : BMVTerms :=
  [(0, bmvClass5), (0, bmvClass44), (0, bmvClass43), (0, bmvClass42),
   (0, bmvClass41), (0, bmvClass40), (0, bmvClass14), (0, bmvClass54),
   (0, bmvClass68), (0, bmvClass67), (0, bmvClass66), (0, bmvClass22),
   (0, bmvClass59), (0, bmvClass71), (0, bmvClass72), (0, bmvClass29),
   (0, bmvClass63), (0, bmvClass35), (0, bmvClass10), (0, bmvClass50),
   (0, bmvClass19), (0, bmvClass49), (0, bmvClass48), (0, bmvClass27),
   (0, bmvClass47), (0, bmvClass46), (0, bmvClass45), (0, bmvClass34),
   (0, bmvClass11), (0, bmvClass51), (0, bmvClass20), (0, bmvClass56),
   (0, bmvClass57), (0, bmvClass28), (0, bmvClass55), (0, bmvClass69),
   (0, bmvClass62), (0, bmvClass38), (0, bmvClass37), (0, bmvClass36),
   (0, bmvClass12), (0, bmvClass52), (0, bmvClass21), (0, bmvClass61),
   (0, bmvClass58), (0, bmvClass60), (0, bmvClass70), (0, bmvClass65),
   (0, bmvClass64), (0, bmvClass31), (0, bmvClass30), (0, bmvClass13),
   (0, bmvClass53), (0, bmvClass23), (0, bmvClass0), (0, bmvClass9),
   (0, bmvClass8), (0, bmvClass7), (0, bmvClass6), (0, bmvClass1),
   (0, bmvClass18), (0, bmvClass17), (0, bmvClass16), (0, bmvClass15),
   (0, bmvClass39), (0, bmvClass2), (0, bmvClass26), (0, bmvClass25),
   (0, bmvClass24), (0, bmvClass32), (0, bmvClass3), (0, bmvClass33),
   (0, bmvClass4)]

private theorem bmvCoefficients0 :
    coefficients (bmvInput.drop 0) = bmvState0 := by
  refine bmvCoefficientChunk bmvInput 0 48 bmvState48 bmvState0
    bmvCoefficients48 ?_
  decide +kernel

private theorem bmvCoefficientsChecked : coefficientsVanish bmvInput = true := by
  change (coefficients bmvInput).all (fun t => decide (t.1 = 0)) = true
  rw [show coefficients bmvInput = bmvState0 from bmvCoefficients0]
  rfl

private theorem bmvTraceGap104 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((10080 : ℚ) : ℂ) * (((1 / 14 : ℚ) : ℂ) * orderedTraceSum A B 10 -
      ((143 / 2 : ℚ) : ℂ) * trace ((A ^ 3 * B * A ^ 2 * B) ^ 2)) =
      weightedGram RefinedBMV.WeightedGram67.G104₀ (fun i => weightedSum (evalWord A B) (RefinedBMV.WeightedGram67.singleton104 RefinedBMV.WeightedGram67.words104₀ i)) 1 1 +
      weightedGram RefinedBMV.WeightedGram67.G104₁ (fun i => weightedSum (evalWord A B) (RefinedBMV.WeightedGram67.singleton104 RefinedBMV.WeightedGram67.words104₁ i)) A A +
      weightedGram RefinedBMV.WeightedGram67.G104₂ (fun i => weightedSum (evalWord A B) (RefinedBMV.WeightedGram67.singleton104 RefinedBMV.WeightedGram67.words104₂ i)) B B := by
  have checked := coefficients_sound (traceWord A B) (traceWord_cyclicRep A B) _ bmvCoefficientsChecked
  apply eq_of_sub_eq_zero
  simp only [bmvInput_eq, RefinedBMV.WeightedGram67.certificate104, weightedSum_append, weightedSum_scale, eval_gapTerms,
    eval_gramTerms A B hA hB, RefinedBMV.WeightedGram67.comparator104_eval, smul_eq_mul, Rat.cast_neg, Rat.cast_one,
    neg_one_mul, evalWord, mul_one, sub_eq_add_neg] at checked ⊢
  norm_num at checked ⊢
  simpa only [add_assoc] using checked

/-- The balanced comparator bounds the ordered-word sum for positive semidefinite A and B.
The block with B on both sides uses positivity of B. -/
private theorem bmvBalancedBound104 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    1001 * (trace ((A ^ 3 * B * A ^ 2 * B) ^ 2)).re ≤
      ((balancedWords 10 4).map fun w => (trace (evalWord A B w)).re).sum := by
  obtain ⟨hd₀, hG₀⟩ := Algebra84.ldlChecks_sound RefinedBMV.WeightedGram67.ldl104₀
  obtain ⟨hd₁, hG₁⟩ := Algebra84.ldlChecks_sound RefinedBMV.WeightedGram67.ldl104₁
  obtain ⟨hd₂, hG₂⟩ := Algebra84.ldlChecks_sound RefinedBMV.WeightedGram67.ldl104₂
  have h₀ := weightedGram_nonneg_of_ldl RefinedBMV.WeightedGram67.G104₀
    (fun i => weightedSum (evalWord A B) (RefinedBMV.WeightedGram67.singleton104 RefinedBMV.WeightedGram67.words104₀ i)) 1 1
    Matrix.PosSemidef.one Matrix.PosSemidef.one RefinedBMV.WeightedGram67.d104₀ RefinedBMV.WeightedGram67.F104₀ hd₀ hG₀
  have h₁ := weightedGram_nonneg_of_ldl RefinedBMV.WeightedGram67.G104₁
    (fun i => weightedSum (evalWord A B) (RefinedBMV.WeightedGram67.singleton104 RefinedBMV.WeightedGram67.words104₁ i)) A A
    hA hA RefinedBMV.WeightedGram67.d104₁ RefinedBMV.WeightedGram67.F104₁ hd₁ hG₁
  have h₂ := weightedGram_nonneg_of_ldl RefinedBMV.WeightedGram67.G104₂
    (fun i => weightedSum (evalWord A B) (RefinedBMV.WeightedGram67.singleton104 RefinedBMV.WeightedGram67.words104₂ i)) B B
    hB hB RefinedBMV.WeightedGram67.d104₂ RefinedBMV.WeightedGram67.F104₂ hd₂ hG₂
  have h := congrArg Complex.re (bmvTraceGap104 A B hA.isHermitian hB.isHermitian)
  simp only [Complex.sub_re, Complex.add_re, real_rat_mul, orderedTraceSum_re] at h
  norm_num at h
  linarith only [h, h₀, h₁, h₂]

private theorem bmvBound104Root {n : ℕ} (X B : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef) (hB : B.PosSemidef) :
    1001 * (trace ((X ^ 10 * B) ^ 4)).re ≤ fourthWordTraceSum 10 (X ^ 4) B := by
  have h := balanced104_of_root X B hX.isHermitian hB.isHermitian
  have hg := bmvBalancedBound104 (X ^ 4) B (hX.pow 4) hB
  rw [← pow_mul X 4 3, ← pow_mul X 4 2] at hg
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans hg

private theorem bmvExponentialBound104 {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    1001 * (trace (exp ((10 : ℝ) • H + (4 : ℝ) • K))).re ≤
      ((balancedWords 10 4).map fun w => (trace (evalWord (exp H) (exp K) w)).re).sum := by
  simpa only [Nat.cast_ofNat, fourthWordTraceSum] using
    exponentialLowerOfRoot 10 1001 H K hH hK bmvBound104Root

private theorem bmvWords_eq_upstream (n m : ℕ) :
    bmvWords n m = RefinedBMV.balancedWords n m := by
  match n, m with
  | 0, 0 => simp only [bmvWords, RefinedBMV.balancedWords]
  | 0, m + 1 =>
      simp only [bmvWords, RefinedBMV.balancedWords, bmvWords_eq_upstream 0 m]
  | n + 1, 0 =>
      simp only [bmvWords, RefinedBMV.balancedWords, bmvWords_eq_upstream n 0]
  | n + 1, m + 1 =>
      simp only [bmvWords, RefinedBMV.balancedWords,
        bmvWords_eq_upstream n (m + 1), bmvWords_eq_upstream (n + 1) m]

private theorem bmvEval_eq_upstream {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (w : List Bool) : bmvEval A B w = RefinedBMV.evalWord A B w := by
  induction w with
  | nil => rfl
  | cons letter tail ih =>
      cases letter <;> simp only [bmvEval, RefinedBMV.evalWord, ih]

theorem wishpool_solution : wishpool_target_prop := by
  intro d H K hH hK
  unfold bmvMeanTenFour
  rw [bmvWords_eq_upstream]
  simp only [bmvEval_eq_upstream]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1001)).2
  simpa only [mul_comm] using bmvExponentialBound104 H K hH hK

