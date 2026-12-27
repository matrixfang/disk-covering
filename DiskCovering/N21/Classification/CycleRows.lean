import DiskCovering.N21.Classification.CycleBook
namespace Cover21
open DiskCover.FaceProjection DiskCover.AngleDag

private def p0 : Pattern := [[0, 0, 2], [3, 14, 14], [7, 14, 14]]
private theorem e0 : Excluded p0 := cycleExclude (start:=11) (es:=[⟨11,12,847000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩,⟨0,3,1770000⟩,⟨3,8,2895000⟩,⟨8,9,847000⟩,⟨9,10,847000⟩,⟨10,11,847000⟩]) (by decide +kernel)
private def p1 : Pattern := [[0, 0, 2], [4, 14, 14], [8, 14, 14]]
private theorem e1 : Excluded p1 := cycleExclude (start:=13) (es:=[⟨13,0,-9153000⟩,⟨0,3,1770000⟩,⟨3,4,847000⟩,⟨4,9,2895000⟩,⟨9,10,847000⟩,⟨10,11,847000⟩,⟨11,12,847000⟩,⟨12,13,847000⟩]) (by decide +kernel)
private def p2 : Pattern := [[0, 14, 14], [4, 14, 14], [5, 15, 15], [9, 15, 15]]
private theorem e2 : Excluded p2 := cycleExclude (start:=5) (es:=[⟨5,10,2895000⟩,⟨10,11,847000⟩,⟨11,12,847000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩,⟨0,5,2895000⟩]) (by decide +kernel)
private def p3 : Pattern := [[0, 0, 2], [5, 14, 14], [9, 14, 14]]
private theorem e3 : Excluded p3 := cycleExclude (start:=0) (es:=[⟨0,3,1770000⟩,⟨3,4,847000⟩,⟨4,5,847000⟩,⟨5,10,2895000⟩,⟨10,11,847000⟩,⟨11,12,847000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩]) (by decide +kernel)
private def p4 : Pattern := [[0, 14, 14], [4, 14, 14], [6, 15, 15], [10, 15, 15]]
private theorem e4 : Excluded p4 := cycleExclude (start:=0) (es:=[⟨0,5,2895000⟩,⟨5,6,847000⟩,⟨6,11,2895000⟩,⟨11,12,847000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩]) (by decide +kernel)
private def p7 : Pattern := [[0, 0, 2], [3, 3, 6]]
private theorem e7 : Excluded p7 := cycleExclude (start:=12) (es:=[⟨12,13,847000⟩,⟨13,0,-9153000⟩,⟨0,3,1770000⟩,⟨3,7,1770000⟩,⟨7,8,847000⟩,⟨8,9,847000⟩,⟨9,10,847000⟩,⟨10,11,847000⟩,⟨11,12,847000⟩]) (by decide +kernel)
private def p8 : Pattern := [[0, 0, 2], [3, 3, 5], [6, 6, 8]]
private theorem e8 : Excluded p8 := cycleExclude (start:=6) (es:=[⟨6,9,1770000⟩,⟨9,10,847000⟩,⟨10,11,847000⟩,⟨11,12,847000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩,⟨0,3,1770000⟩,⟨3,6,1770000⟩]) (by decide +kernel)
private def p9 : Pattern := [[0, 0, 2], [3, 3, 5], [6, 14, 14], [9, 14, 14]]
private theorem e9 : Excluded p9 := cycleExclude (start:=0) (es:=[⟨0,3,1770000⟩,⟨3,6,1770000⟩,⟨6,10,2895000⟩,⟨10,11,847000⟩,⟨11,12,847000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩]) (by decide +kernel)
private def p10 : Pattern := [[0, 0, 2], [3, 3, 5], [8, 8, 10]]
private theorem e10 : Excluded p10 := cycleExclude (start:=0) (es:=[⟨0,3,1770000⟩,⟨3,6,1770000⟩,⟨6,7,847000⟩,⟨7,8,847000⟩,⟨8,11,1770000⟩,⟨11,12,847000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩]) (by decide +kernel)
private def p11 : Pattern := [[0, 0, 2], [6, 6, 9]]
private theorem e11 : Excluded p11 := cycleExclude (start:=3) (es:=[⟨3,4,847000⟩,⟨4,5,847000⟩,⟨5,6,847000⟩,⟨6,10,1770000⟩,⟨10,11,847000⟩,⟨11,12,847000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩,⟨0,3,1770000⟩]) (by decide +kernel)
private def p12 : Pattern := [[0, 0, 2], [3, 3, 5], [7, 14, 14], [10, 14, 14]]
private theorem e12 : Excluded p12 := cycleExclude (start:=13) (es:=[⟨13,0,-9153000⟩,⟨0,3,1770000⟩,⟨3,6,1770000⟩,⟨6,7,847000⟩,⟨7,11,2895000⟩,⟨11,12,847000⟩,⟨12,13,847000⟩]) (by decide +kernel)
private def p14 : Pattern := [[0, 0, 2], [3, 3, 5], [8, 14, 14], [11, 14, 14]]
private theorem e14 : Excluded p14 := cycleExclude (start:=0) (es:=[⟨0,3,1770000⟩,⟨3,6,1770000⟩,⟨6,7,847000⟩,⟨7,8,847000⟩,⟨8,12,2895000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩]) (by decide +kernel)
private def p15 : Pattern := [[0, 0, 2], [6, 14, 14], [10, 14, 14]]
private theorem e15 : Excluded p15 := cycleExclude (start:=3) (es:=[⟨3,4,847000⟩,⟨4,5,847000⟩,⟨5,6,847000⟩,⟨6,11,2895000⟩,⟨11,12,847000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩,⟨0,3,1770000⟩]) (by decide +kernel)
private def p16 : Pattern := [[0, 0, 2], [3, 14, 14], [6, 14, 14], [7, 7, 9]]
private theorem e16 : Excluded p16 := cycleExclude (start:=0) (es:=[⟨0,3,1770000⟩,⟨3,7,2895000⟩,⟨7,10,1770000⟩,⟨10,11,847000⟩,⟨11,12,847000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩]) (by decide +kernel)
private def p17 : Pattern := [[0, 0, 3], [4, 14, 14], [7, 14, 14]]
private theorem e17 : Excluded p17 := cycleExclude (start:=10) (es:=[⟨10,11,847000⟩,⟨11,12,847000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩,⟨0,4,1770000⟩,⟨4,8,2895000⟩,⟨8,9,847000⟩,⟨9,10,847000⟩]) (by decide +kernel)
private def p18 : Pattern := [[0, 0, 2], [3, 14, 14], [6, 14, 14], [8, 8, 10]]
private theorem e18 : Excluded p18 := cycleExclude (start:=12) (es:=[⟨12,13,847000⟩,⟨13,0,-9153000⟩,⟨0,3,1770000⟩,⟨3,7,2895000⟩,⟨7,8,847000⟩,⟨8,11,1770000⟩,⟨11,12,847000⟩]) (by decide +kernel)
private def p19 : Pattern := [[0, 0, 2], [3, 14, 14], [6, 14, 14], [9, 9, 11]]
private theorem e19 : Excluded p19 := cycleExclude (start:=13) (es:=[⟨13,0,-9153000⟩,⟨0,3,1770000⟩,⟨3,7,2895000⟩,⟨7,8,847000⟩,⟨8,9,847000⟩,⟨9,12,1770000⟩,⟨12,13,847000⟩]) (by decide +kernel)
private def p20 : Pattern := [[0, 0, 2], [3, 14, 14], [6, 14, 14], [10, 10, 12]]
private theorem e20 : Excluded p20 := cycleExclude (start:=0) (es:=[⟨0,3,1770000⟩,⟨3,7,2895000⟩,⟨7,8,847000⟩,⟨8,9,847000⟩,⟨9,10,847000⟩,⟨10,13,1770000⟩,⟨13,0,-9153000⟩]) (by decide +kernel)
private def p21 : Pattern := [[0, 0, 3], [7, 14, 14], [10, 14, 14]]
private theorem e21 : Excluded p21 := cycleExclude (start:=7) (es:=[⟨7,11,2895000⟩,⟨11,12,847000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩,⟨0,4,1770000⟩,⟨4,5,847000⟩,⟨5,6,847000⟩,⟨6,7,847000⟩]) (by decide +kernel)
private def p22 : Pattern := [[0, 0, 2], [4, 4, 6], [8, 14, 14], [11, 14, 14]]
private theorem e22 : Excluded p22 := cycleExclude (start:=8) (es:=[⟨8,12,2895000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩,⟨0,3,1770000⟩,⟨3,4,847000⟩,⟨4,7,1770000⟩,⟨7,8,847000⟩]) (by decide +kernel)
private def p23 : Pattern := [[0, 0, 2], [5, 5, 8]]
private theorem e23 : Excluded p23 := cycleExclude (start:=0) (es:=[⟨0,3,1770000⟩,⟨3,4,847000⟩,⟨4,5,847000⟩,⟨5,9,1770000⟩,⟨9,10,847000⟩,⟨10,11,847000⟩,⟨11,12,847000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩]) (by decide +kernel)
private def p25 : Pattern := [[0, 0, 2], [4, 14, 14], [7, 14, 14], [9, 9, 11]]
private theorem e25 : Excluded p25 := cycleExclude (start:=12) (es:=[⟨12,13,847000⟩,⟨13,0,-9153000⟩,⟨0,3,1770000⟩,⟨3,4,847000⟩,⟨4,8,2895000⟩,⟨8,9,847000⟩,⟨9,12,1770000⟩]) (by decide +kernel)
private def p28 : Pattern := [[0, 0, 3], [6, 14, 14], [9, 14, 14]]
private theorem e28 : Excluded p28 := cycleExclude (start:=10) (es:=[⟨10,11,847000⟩,⟨11,12,847000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩,⟨0,4,1770000⟩,⟨4,5,847000⟩,⟨5,6,847000⟩,⟨6,10,2895000⟩]) (by decide +kernel)
private def p32 : Pattern := [[0, 0, 3], [5, 14, 14], [8, 14, 14]]
private theorem e32 : Excluded p32 := cycleExclude (start:=10) (es:=[⟨10,11,847000⟩,⟨11,12,847000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩,⟨0,4,1770000⟩,⟨4,5,847000⟩,⟨5,9,2895000⟩,⟨9,10,847000⟩]) (by decide +kernel)
private def p35 : Pattern := [[0, 14, 14], [4, 14, 14], [7, 15, 15], [11, 15, 15]]
private theorem e35 : Excluded p35 := cycleExclude (start:=0) (es:=[⟨0,5,2895000⟩,⟨5,6,847000⟩,⟨6,7,847000⟩,⟨7,12,2895000⟩,⟨12,13,847000⟩,⟨13,0,-9153000⟩]) (by decide +kernel)
private def p36 : Pattern := [[0, 14, 14], [3, 14, 14], [4, 15, 15], [7, 15, 15], [8, 16, 16], [12, 16, 16]]
private theorem e36 : Excluded p36 := cycleExclude (start:=8) (es:=[⟨8,13,2895000⟩,⟨13,0,-9153000⟩,⟨0,4,2895000⟩,⟨4,8,2895000⟩]) (by decide +kernel)
private def p37 : Pattern := [[0, 14, 14], [3, 14, 14], [4, 15, 15], [8, 15, 15], [9, 16, 16], [12, 16, 16]]
private theorem e37 : Excluded p37 := cycleExclude (start:=4) (es:=[⟨4,9,2895000⟩,⟨9,13,2895000⟩,⟨13,0,-9153000⟩,⟨0,4,2895000⟩]) (by decide +kernel)

def cycleLibrary : Book := (merge (merge (merge (merge ⟨[p0],by intro F m; simp at m; subst F; exact e0⟩ (merge ⟨[p1],by intro F m; simp at m; subst F; exact e1⟩ ⟨[p2],by intro F m; simp at m; subst F; exact e2⟩)) (merge ⟨[p3],by intro F m; simp at m; subst F; exact e3⟩ (merge ⟨[p4],by intro F m; simp at m; subst F; exact e4⟩ ⟨[p7],by intro F m; simp at m; subst F; exact e7⟩))) (merge (merge ⟨[p8],by intro F m; simp at m; subst F; exact e8⟩ (merge ⟨[p9],by intro F m; simp at m; subst F; exact e9⟩ ⟨[p10],by intro F m; simp at m; subst F; exact e10⟩)) (merge (merge ⟨[p11],by intro F m; simp at m; subst F; exact e11⟩ ⟨[p12],by intro F m; simp at m; subst F; exact e12⟩) (merge ⟨[p14],by intro F m; simp at m; subst F; exact e14⟩ ⟨[p15],by intro F m; simp at m; subst F; exact e15⟩)))) (merge (merge (merge ⟨[p16],by intro F m; simp at m; subst F; exact e16⟩ (merge ⟨[p17],by intro F m; simp at m; subst F; exact e17⟩ ⟨[p18],by intro F m; simp at m; subst F; exact e18⟩)) (merge (merge ⟨[p19],by intro F m; simp at m; subst F; exact e19⟩ ⟨[p20],by intro F m; simp at m; subst F; exact e20⟩) (merge ⟨[p21],by intro F m; simp at m; subst F; exact e21⟩ ⟨[p22],by intro F m; simp at m; subst F; exact e22⟩))) (merge (merge ⟨[p23],by intro F m; simp at m; subst F; exact e23⟩ (merge ⟨[p25],by intro F m; simp at m; subst F; exact e25⟩ ⟨[p28],by intro F m; simp at m; subst F; exact e28⟩)) (merge (merge ⟨[p32],by intro F m; simp at m; subst F; exact e32⟩ ⟨[p35],by intro F m; simp at m; subst F; exact e35⟩) (merge ⟨[p36],by intro F m; simp at m; subst F; exact e36⟩ ⟨[p37],by intro F m; simp at m; subst F; exact e37⟩)))))

end Cover21
