module
import Conjectures.RoosSeiringer.CertificateArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024
namespace RoosSeiringer.Certificate.Bench
open RoosSeiringer.Certificate

def h (k : ℕ) : ℚ := ∑ j ∈ Finset.range k, 1 / ((j : ℚ) + 1)
def o (k : ℕ) : ℚ := ∑ j ∈ Finset.range k, 1 / (2 * (j : ℚ) + 1)
def a (k : ℕ) : ℚ := ((k : ℚ) - 1) / (2 * (k : ℚ) - 1)
def b (k : ℕ) : ℚ := 1 - (2 * (k : ℚ) - 1) * o k / ((k : ℚ) * (2 * (k : ℚ) + 1)) - 2 * h k / (2 * (k : ℚ) + 1)
structure State where
  term : Interval
  even : Interval
  odd : Interval

def ev (x : ℚ) : ℕ → State
  | 0 => ⟨Interval.one, Interval.zero, Interval.zero⟩
  | k+1 =>
    let prev := ev x k
    let t := prev.term.scale (4*x*x/((2*(k:ℚ)+1)*(2*(k:ℚ)+2)))
    let ea := t.scale (a (k+1))
    let ob := t.scale (b (k+1))
    if (k+1)%2 = 0 then ⟨t, prev.even.add ea, prev.odd.add ob⟩
    else ⟨t, prev.even.sub ea, prev.odd.sub ob⟩

def piI : Interval := ⟨(Interval.ofRat (314159265358979323846/10^20)).lo,
  (Interval.ofRat (314159265358979323847/10^20)).hi⟩
def fi (x : ℚ) : Interval :=
  let v := ev x 160
  ((piI.mul v.even).add (v.odd.scale x)).scale (1/4)


example : (fi (4135/4096)).lo - 2^256 = 5974193572526162980882267080851686002428721454134791797606601008978201409450117441383753952541966504669143838347503 := by
  decide +kernel

example : (fi (2501/512)).lo - 2^256 = 50726842385995514895309705304823088606988764700417322540864508690053478210956582469762127968356379870462964281887161 := by
  decide +kernel

example : (fi (8897/512)).lo - 2^256 = 103731175395192995510536636362216236591240402874048296687636517842460478922658111832734313185844657731654094363467735 := by
  decide +kernel

example : (fi (10201/256)).lo - 2^256 = 485155306134250497458842100396674658272593552940318319851352561587560533440452750367779970984905900054811341785292346 := by
  decide +kernel
end RoosSeiringer.Certificate.Bench
