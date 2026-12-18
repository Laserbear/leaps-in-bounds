import BookExtension.QuadraticNineData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowNineLoc1 : List (Cap × ℕ) := [
    (⟨0, 1, 347287086⟩, 0x80007f4c80b4800080007f4c80b48000),
    (⟨1, 2, 68626593⟩, 0x804980b4800b7fa97fc37ff57ff07ffb),
    (⟨0, 1, 3442433508⟩, 0x7fd87fed7fed800080b4801380137ff4),
    (⟨0, 1, 2871322434⟩, 0x7f507fe47fe47fbf7f4c801c801c801e),
    (⟨0, 1, 1277472078⟩, 0x7f5d80028002801380b47ffe7ffe7ff7),
    (⟨0, 1, 169860303⟩, 0x7f8d7f4c7f4c7f66800380b480b4800e),
    (⟨1, 2, 57381975⟩, 0x7fba7fdc8028800280b47fd880068009),
    (⟨1, 2, 2963915001⟩, 0x7fc58020800b7fc77f4c7ff5800e8020),
    (⟨0, 1, 1236355920⟩, 0x80897ffe7ffe80b47fd8800280027f95),
    (⟨1, 2, 9600921990⟩, 0x7fed7fe68003800680787ffd7ff08006),
    (⟨1, 2, 1442235348⟩, 0x80587fe98001801280787fff800c7fe4),
    (⟨0, 1, 6213807⟩, 0x80787fb97fb980047fdf804780477fdf),
    (⟨1, 2, 7094093958⟩, 0x7ff380087fee7ff87f88801280088004),
    (⟨1, 2, 260455572⟩, 0x7fad806280187fb180787fe880048000),
    (⟨0, 1, 4829324886⟩, 0x80787fef7fef800d8063801180117feb),
    (⟨1, 2, 4651320411⟩, 0x80287fda7ffb800e807880057ff77ff8),
    (⟨1, 2, 34386165⟩, 0x7fe88031800f7fef80787ff17fcb8010)]

def chunkNineLoc10 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[1]?.getD []) (fun x y z => (locQuads rayNine 3 (get S5_3 1) rowNineLoc1 x y z).lo)

def chunkNineLoc11 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[1]?.getD []) (fun x y z => (locQuads rayNine 3 (get S5_3 1) rowNineLoc1 x y z).mid)

def chunkNineLoc12 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[1]?.getD []) (fun x y z => (locQuads rayNine 3 (get S5_3 1) rowNineLoc1 x y z).hi)

end BookExtension.Flags
