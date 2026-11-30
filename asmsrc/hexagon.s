; hexagon.s -- hexagon.axx の抜粋の試験（mktest.py が作り、ファイル全体を llvm-mc 19 と照合済み）。
; 命令表から満遍なく選んだ行と、パケット・endloop・new-value・定数拡張子・擬似命令の行。
; llvm-mc の { a; b } は a !! b、:endloop0 はパケットの頭の endloop0、コンパウンドの ; は \;。
; 分岐の的はその行のラベルからの距離で書く（数を書くと axx は番地として読む）。
H0: r21 = abs(r23)
H1: r2 = abs(r9)
H2: r13 = add(r22.l,r20.h)
H3: r10 = add(r17.l,r30.h)
H4: r10 = and(r10,#60)
H5: r31 = and(r25,#-512)
H6: r31 = maxu(r0,r8)
H7: r22 = maxu(r5,r17)
H8: r14 = or(r27,r9)
H9: r30 = or(r14,r23)
H10: p1 = and(p0,p1) !! if (!p1.new) r28 = and(r30,r28)
H11: p2 = and(p0,p1) !! if (!p2.new) r19 = and(r9,r24)
H12: p3 = and(p0,p1) !! if (!p3.new) r4 = xor(r30,r16)
H13: p0 = and(p0,p1) !! if (!p0.new) r13 = xor(r6,r7)
H14: r16 = sub(r24.l,r26.h):<<16
H15: r12 = sub(r18.l,r3.h):<<16
H16: r30 = sub(lr,r5):sat
H17: r31 = sub(r17,r8):sat
H18: r4 = sxth(r22)
H19: r10 = sxth(r26)
H20: if (p1) r5:4 = r15:14
H21: if (p1) r9:8 = r7:6
H22: r27:26 = vaddh(r25:24,r25:24):sat
H23: r23:22 = vaddh(r23:22,r9:8):sat
H24: r3:2 = vavguh(r25:24,r23:22):rnd
H25: r29:28 = vavguh(r29:28,r19:18):rnd
H26: p0 = vcmpw.gt(r11:10,r29:28)
H27: p3 = vcmpw.gt(r21:20,r25:24)
H28: r21:20 = vminuh(r23:22,r3:2)
H29: r23:22 = vminuh(r25:24,r15:14)
H30: r11:10 += vrsadub(r27:26,r15:14)
H31: r17:16 += vrsadub(r31:30,r9:8)
H32: r29 = zxth(r23)
H33: r13 = zxth(r20)
H34: p2 = cmpb.gt(r31,#-70)
H35: p1 = cmpb.gt(r8,#-128)
H36: r21 = cround(r9,#17)
H37: r14 = cround(sp,#0)
H38: p0 = and(p0,p1) !! if (p0.new) r13 = asrh(r1)
H39: p1 = and(p0,p1) !! if (p1.new) r31 = asrh(r4)
H40: p0 = and(p0,p1) !! if (p0.new) r9 = zxtb(r11)
H41: p0 = and(p0,p1) !! if (p0.new) r24 = zxtb(r16)
H42: r21 = round(r9,r20):sat
H43: r27 = round(r9,r0):sat
H44: p0 = vcmph.gtu(r17:16,#5)
H45: p0 = vcmph.gtu(r29:28,#0)
H46: r1:0,p2 = vacsh(r3:2,r25:24)
H47: r9:8,p1 = vacsh(r27:26,r13:12)
H48: p2 = bitsclr(sp,r17)
H49: p1 = bitsclr(r17,sp)
H50: p2 = cmp.eq(fp,#26)
H51: p3 = cmp.eq(r16,#-512)
H52: r27:26 = mask(p0)
H53: r7:6 = mask(p1)
H54: r23:22 = vmux(p2,r1:0,r1:0)
H55: r23:22 = vmux(p1,r3:2,r29:28)
H56: p0 = !cmp.eq(r14,#-201)
H57: p2 = !cmp.eq(r18,#-512)
H58: r13:12 = convert_df2d(r29:28)
H59: r25:24 = convert_df2d(r9:8)
H60: r7:6 = convert_sf2ud(r15)
H61: r23:22 = convert_sf2ud(r8)
H62: r21:20 = dfadd(r19:18,r17:16)
H63: r3:2 = dfadd(r15:14,r19:18)
H64: r19:18 += dfmpylh(r3:2,r19:18)
H65: r19:18 += dfmpylh(r25:24,r27:26)
H66: fp += sfmpy(r1,r6)
H67: r3 += sfmpy(r7,r31)
H68: r0 = sfsub(r4,r4)
H69: r3 = sfsub(r2,fp)
H70: jump H70-3276356
H71: if (r0>=#0) jump:nt H71+7476
H72: if (r31>=#0) jump:nt H72-16384
H73: if (r10!=#0) jump:nt H73+9708
H74: if (r21!=#0) jump:nt H74-16384
H75: p3 = sp1loop0(H75-248,#459)
H76: p3 = sp1loop0(H76-256,#0)
H77: r22 = add(r0,r0) !! if (!cmp.eq(r22.new,r6)) jump:t H77+76
H78: r22 = add(r0,r0) !! if (!cmp.eq(r22.new,lr)) jump:t H78-1024
H79: r0 = add(r0,r0) !! if (!cmp.eq(r0.new,#30)) jump:t H79-324
H80: r25 = add(r0,r0) !! if (!cmp.eq(r25.new,#0)) jump:t H80-1024
H81: r21 = add(r0,r0) !! if (!cmp.eq(r21.new,#-1)) jump:t H81+204
H82: r12 = add(r0,r0) !! if (!cmp.eq(r12.new,#-1)) jump:t H82-1024
H83: r12 = add(r0,r0) !! if (!cmp.gt(r12.new,sp)) jump:t H83-336
H84: r14 = add(r0,r0) !! if (!cmp.gt(r14.new,r3)) jump:t H84-1024
H85: r7 = add(r0,r0) !! if (!cmp.gt(r7.new,#9)) jump:t H85+472
H86: r23 = add(r0,r0) !! if (!cmp.gt(r23.new,#0)) jump:t H86-1024
H87: r21 = add(r0,r0) !! if (!cmp.gt(r21.new,#-1)) jump:t H87-596
H88: r7 = add(r0,r0) !! if (!cmp.gt(r7.new,#-1)) jump:t H88-1024
H89: r20 = add(r0,r0) !! if (!cmp.gtu(r20.new,r25)) jump:t H89-884
H90: r14 = add(r0,r0) !! if (!cmp.gtu(r14.new,sp)) jump:t H90-1024
H91: r8 = add(r0,r0) !! if (!cmp.gtu(r8.new,#13)) jump:t H91+88
H92: r19 = add(r0,r0) !! if (!cmp.gtu(r19.new,#0)) jump:t H92-1024
H93: r8 = add(r0,r0) !! if (!cmp.gt(r5,r8.new)) jump:t H93+28
H94: r17 = add(r0,r0) !! if (!cmp.gt(r26,r17.new)) jump:t H94-1024
H95: p0 = and(p0,p1) !! p0 = tstbit(r0,#0)\; if (!p0.new) jump:nt H95+280
H96: p0 = and(p0,p1) !! p0 = tstbit(r20,#0)\; if (!p0.new) jump:nt H96-1024
H97: r11:10 = memb_fifo(r28++m1:brev)
H98: r11:10 = memb_fifo(r0++m0:brev)
H99: r1:0 = memh_fifo(r11)
H100: r31:30 = memh_fifo(r17)
H101: r9:8 = membh(r22++#20)
H102: r23:22 = membh(r12++#-32)
H103: r11:10 = memubh(r22++#20:circ(m1))
H104: r31:30 = memubh(r7++#-32:circ(m1))
H105: r2 = memb(gp+#41425)
H106: sp = memb(gp+#0)
H107: r13 = memh(r14++I:circ(m0))
H108: r0 = memh(r2++I:circ(m0))
H109: r3 = memw(gp+#15212)
H110: r25 = memw(gp+#0)
H111: r10 = memuh(r18++I:circ(m1))
H112: r14 = memuh(sp++I:circ(m0))
H113: p2 = and(p0,p1) !! if (!p2.new) r13 = memb(r31)
H114: p0 = and(p0,p1) !! if (!p0.new) r1 = memb(r13)
H115: p0 = and(p0,p1) !! if (!p0.new) r17:16 = memd(r13)
H116: p3 = and(p0,p1) !! if (!p3.new) r17:16 = memd(r24)
H117: p2 = and(p0,p1) !! if (!p2.new) r3 = memh(sp)
H118: p1 = and(p0,p1) !! if (!p1.new) fp = memh(r18)
H119: p1 = and(p0,p1) !! if (!p1.new) r25 = memw(r4)
H120: p1 = and(p0,p1) !! if (!p1.new) r25 = memw(r13)
H121: p3 = and(p0,p1) !! if (!p3.new) r23 = memub(r12)
H122: p0 = and(p0,p1) !! if (!p0.new) r16 = memub(r7)
H123: p1 = and(p0,p1) !! if (!p1.new) r25 = memuh(r1)
H124: p3 = and(p0,p1) !! if (!p3.new) r15 = memuh(r21)
H125: memw(r11) += r28
H126: memw(fp) += r18
H127: memw(r11) += #20
H128: memw(r17) += #0
H129: memw(r20) = setbit(#14)
H130: memw(r30) = setbit(#0)
H131: r14 = membh(r10<<#1+#32)
H132: r10 = membh(r13<<#0+#0)
H133: r15:14 = memd(r16=#13)
H134: r23:22 = memd(r9=#0)
H135: r13 = memuh(r20=#54)
H136: r8 = memuh(r28=#0)
H137: p0 = and(p0,p1) !! if (!p0.new) r3 = memb(#10)
H138: p2 = and(p0,p1) !! if (!p2.new) r31 = memb(#0)
H139: p3 = and(p0,p1) !! if (p3.new) r3:2 = memd(#49)
H140: p0 = and(p0,p1) !! if (p0.new) r29:28 = memd(#0)
H141: p2 = and(p0,p1) !! if (!p2.new) r12 = memw(#36)
H142: p2 = and(p0,p1) !! if (!p2.new) r14 = memw(#0)
H143: p1 = and(p0,p1) !! if (p1.new) r7 = memub(#10)
H144: p3 = and(p0,p1) !! if (p3.new) r29 = memub(#0)
H145: p0 = and(p0,p1) !! if (!p0.new) r27:26 = dealloc_return(r30):nt:raw
H146: p0 = and(p0,p1) !! if (!p0.new) r5:4 = dealloc_return(r6):nt:raw
H147: memb(r18) -= r24
H148: memb(r7) -= r19
H149: r23:22 += cmpy(fp,fp):sat
H150: r11:10 += cmpy(r20,r27):sat
H151: r25:24 = cmpy(r16,r26*):sat
H152: r29:28 = cmpy(sp,r3*):sat
H153: r17:16 = mpyu(r15,r12)
H154: r25:24 = mpyu(fp,r6)
H155: r17:16 += vmpyweh(r7:6,r29:28):rnd:sat
H156: r17:16 += vmpyweh(r27:26,r13:12):rnd:sat
H157: r19:18 = vmpywoh(r21:20,r15:14):rnd:sat
H158: r11:10 = vmpywoh(r27:26,r29:28):rnd:sat
H159: r1:0 = vmpyweuh(r27:26,r27:26):rnd:sat
H160: r25:24 = vmpyweuh(r7:6,r21:20):rnd:sat
H161: r23 += mpy(r25.l,r27.l):<<1
H162: r4 += mpy(r24.l,r19.l):<<1
H163: r30 = mpy(r7.h,r15.l):<<1
H164: r3 = mpy(r28.h,r25.l):<<1
H165: r30 -= mpy(r17.l,r23.l):<<1
H166: r31 -= mpy(r9.l,r27.l):<<1
H167: r15 = mpy(r23.h,r12.l):<<1:rnd
H168: r15 = mpy(r9.h,r6.l):<<1:rnd
H169: r12 = mpy(r0.l,r24.l):<<1:sat
H170: r24 = mpy(r19.l,r31.l):<<1:sat
H171: r11:10 += mpy(r7.h,r29.h)
H172: r27:26 += mpy(r14.h,r24.h)
H173: r5:4 = mpy(r9.l,r4.h)
H174: r7:6 = mpy(r23.l,r15.h)
H175: r15:14 = mpy(r2.h,r2.h):rnd
H176: r5:4 = mpy(r0.h,r31.h):rnd
H177: r25 = mpysu(r22,r2)
H178: lr = mpysu(r31,r0)
H179: r6 = mpyu(r11.h,r12.l):<<1
H180: sp = mpyu(r10.h,r3.l):<<1
H181: r6 -= mpyu(r29.l,r19.l):<<1
H182: fp -= mpyu(r12.l,r31.l):<<1
H183: r23:22 = mpyu(r16.h,r5.l)
H184: r13:12 = mpyu(r0.h,r11.l)
H185: r31:30 -= mpyu(r9.l,r0.l)
H186: r21:20 -= mpyu(r14.l,r15.l)
H187: r29:28 = vcmpyi(r27:26,r15:14):<<1:sat
H188: r25:24 = vcmpyi(r27:26,r1:0):<<1:sat
H189: r27:26 += vmpyh(r3,r11):sat
H190: r25:24 += vmpyh(r3,r0):sat
H191: r16 = vraddh(r19:18,r13:12)
H192: r20 = vraddh(r9:8,r17:16)
H193: r19:18 += vrcmpys(r3:2,r29:28):<<1:sat:raw:lo
H194: r9:8 += vrcmpys(r31:30,r21:20):<<1:sat:raw:lo
H195: r9 &= or(r7,r16)
H196: r16 &= or(r22,r20)
H197: r1 -= mpy(r27,r28):<<1:sat
H198: r20 -= mpy(r2,r4):<<1:sat
H199: r11:10 = vrmpyweh(r11:10,r19:18):<<1
H200: r25:24 = vrmpyweh(r15:14,r21:20):<<1
H201: r25:24 += vmpybu(r4,r23)
H202: r17:16 += vmpybu(r20,r22)
H203: r13:12 += cmpyiw(r31:30,r19:18*)
H204: r13:12 += cmpyiw(r3:2,r25:24*)
H205: lr = cmpyrw(r21:20,r23:22):<<1:rnd:sat
H206: r17 = cmpyrw(r7:6,r5:4):<<1:rnd:sat
H207: memh(#4602) = r10.h
H208: memh(#0) = r16.h
H209: r21:20 -= asl(r25:24,#1)
H210: r21:20 -= asl(r31:30,#0)
H211: r13:12 = asl(r15:14,r3)
H212: r23:22 = asl(r7:6,r21)
H213: r7:6 = vaslh(r29:28,r0)
H214: r5:4 = vaslh(r9:8,sp)
H215: r21 -= asr(fp,#20)
H216: r6 -= asr(r13,#0)
H217: r25:24 ^= asr(r21:20,r29)
H218: r29:28 ^= asr(r25:24,r29)
H219: r1:0 = decbin(r3:2,r1:0)
H220: r31:30 = decbin(r3:2,r17:16)
H221: r4 = ct1(r3)
H222: r24 = ct1(r16)
H223: r15:14 = lfs(r31:30,r13:12)
H224: r19:18 = lfs(r17:16,r13:12)
H225: r9:8 = vlslh(r29:28,r19)
H226: r15:14 = vlslh(r1:0,r28)
H227: r30 |= lsr(r1,#10)
H228: r24 |= lsr(r21,#0)
H229: r28 &= lsr(r7,r1)
H230: r29 &= lsr(r19,r11)
H231: r23 = add(r0,r0) !! if (!p2) memb(r4+#3) = r23.new
H232: r14 = add(r0,r0) !! if (!p0) memb(r4+#0) = r14.new
H233: if (!p3) memd(lr+#320) = r15:14
H234: if (!p1) memd(sp+#0) = r17:16
H235: if (p1) memh(r19+#124) = r23.h
H236: if (p3) memh(r9+#0) = r16.h
H237: r13 = add(r0,r0) !! if (p3) memh(r30+#76) = r13.new
H238: r14 = add(r0,r0) !! if (p3) memh(r5+#0) = r14.new
H239: r3 = add(r0,r0) !! if (!p3) memw(r11+#48) = r3.new
H240: r25 = add(r0,r0) !! if (!p1) memw(r10+#0) = r25.new
H241: r30 = setbit(r17,#24)
H242: fp = setbit(r22,#0)
H243: memb(r11) = r9
H244: memb(r22) = r24
H245: memd(r16++#40:circ(m0)) = r29:28
H246: memd(r15++#-64:circ(m0)) = r5:4
H247: memh(r19) = r24.h
H248: memh(r7) = r24.h
H249: r13 = add(r0,r0) !! memh(r20++#-6:circ(m1)) = r13.new
H250: r4 = add(r0,r0) !! memh(r24++#-16:circ(m0)) = r4.new
H251: memw(r22) = lr
H252: memw(r12) = r1
H253: memw_rl(r24):st = r9
H254: memw_rl(r31):st = r10
H255: r4 = togglebit(r16,r8)
H256: r18 = togglebit(lr,r5)
H257: r23 = vsathub(r31:30)
H258: r13 = vsathub(r9:8)
H259: r14 = vtrunehb(r29:28)
H260: sp = vtrunehb(r5:4)
H261: r23 = add(clb(r13:12),#11)
H262: r29 = add(clb(r19:18),#-32)
H263: r16 = or(#158,asl(r16,#2))
H264: r5 = or(#0,asl(r5,#0))
H265: p0 = and(p0,p1) !! r15 = add(r0,r0) !! if (!p0.new) memb(r26+#18) = r15.new
H266: p2 = and(p0,p1) !! r13 = add(r0,r0) !! if (!p2.new) memb(r23+#0) = r13.new
H267: p0 = and(p0,p1) !! if (p0.new) memb(r27+#45) = r6
H268: p1 = and(p0,p1) !! if (p1.new) memb(r21+#0) = r9
H269: p0 = and(p0,p1) !! if (p0.new) memd(r19+#304) = r27:26
H270: p2 = and(p0,p1) !! if (p2.new) memd(r13+#0) = r7:6
H271: p2 = and(p0,p1) !! if (p2.new) memh(r12+#110) = r26.h
H272: p1 = and(p0,p1) !! if (p1.new) memh(r13+#0) = r18.h
H273: p2 = and(p0,p1) !! r21 = add(r0,r0) !! if (!p2.new) memh(r13+#114) = r21.new
H274: p2 = and(p0,p1) !! r27 = add(r0,r0) !! if (!p2.new) memh(r25+#0) = r27.new
H275: p0 = and(p0,p1) !! if (p0.new) memh(r14+#124) = r5
H276: p0 = and(p0,p1) !! if (p0.new) memh(r11+#0) = r1
H277: p2 = and(p0,p1) !! r18 = add(r0,r0) !! if (!p2.new) memw(r4+#140) = r18.new
H278: p1 = and(p0,p1) !! r19 = add(r0,r0) !! if (!p1.new) memw(r7+#0) = r19.new
H279: p2 = and(p0,p1) !! if (p2.new) memw(r17+#32) = r9
H280: p3 = and(p0,p1) !! if (p3.new) memw(r11+#0) = r23
H281: if (p0) memb(r22+#25) = #-13
H282: if (p2) memb(sp+#0) = #-32
H283: p0 = and(p0,p1) !! if (p0.new) memh(r30+#76) = #12
H284: p3 = and(p0,p1) !! if (p3.new) memh(r5+#0) = #-32
H285: memb(sp=#3) = r1
H286: memb(r8=#0) = r9
H287: memh(r16=#37) = r25
H288: memh(r0=#0) = r13
H289: r20 = add(r0,sub(#2,r11))
H290: r16 = add(r25,sub(#-32,fp))
H291: r30 = vasrhub(r27:26,#14):rnd:sat
H292: r14 = vasrhub(r1:0,#0):rnd:sat
H293: r28 = rol(r8,#5)
H294: r24 = rol(r3,#0)
H295: crswap(r2,sgp0)
H296: r30 = dctagr(lr)
H297: r14 = dctagr(r1)
H298: ictagw(r26,r18)
H299: ictagw(r19,r22)
H300: syncht
H301: r31 = l2tagr(r17)
H302: r9 = l2tagr(r4)
H303: l2gunlock
H304: dmresume(r3)
H305: r13:12 = add(r22,r31:30)
H306: r15:14 = add(r9,r9:8)
H307: r23:22 = r3:2
H308: r1:0 = r9:8
H309: r5:4 = #108
H310: r5:4 = #-128
H311: p2 = cmp.ge(r28,#0)
H312: p2 = cmp.ge(r1,#-128)
H313: p1 = cmp.geu(r7,#209)
H314: p3 = cmp.geu(r10,#0)
H315: r4 = mpyi(r2,#81)
H316: r17 = mpyi(r28,#255)
H317: r31:30 = asrrnd(r15:14,#1)
H318: r9:8 = asrrnd(r27:26,#0)
H319: r28 = asrrnd(r10,#8)
H320: r19 = asrrnd(r2,#0)
H321: r14 = tableidxd(r6,#11,#-5)
H322: r26 = tableidxd(r20,#0,#-32)
H323: r18 = tableidxh(r31,#0,#24)
H324: r29 = tableidxh(lr,#0,#-32)
H325: r17 = tableidxw(r29,#6,#-1)
H326: r30 = tableidxw(r8,#0,#-32)
H327: r25:24 = vasrh(r21:20,#4):rnd
H328: r13:12 = vasrh(r21:20,#0):rnd
H329: r0 = add(r1,r2) !! r3 = memw(r4+#8)
H330: r2 = #5 !! memw(r1+#0) = r2.new
H331: r2 = ##0x12345 !! r3 = #6 !! memw(r1+#0) = r2.new
H332: r2 = #5 !! r3 = #6 !! r4 = #7 !! memw(r1+#0) = r2.new
H333: endloop0 !! r0 = r1 !! r2 = r3
H334: endloop1 !! r0 = r1 !! r2 = r3 !! r4 = r5
H335: endloop01 !! r0 = r1 !! r2 = r3 !! r4 = r5
H336: endloop0 !! r0 = ##0x12345 !! r2 = r3
H337: endloop0 !! r0 = r1
H338: endloop1 !! r0 = r1 !! r2 = r3
H339: r0 = memw(r1+#100000)
H340: r0 = memw(r1+##8)
H341: r1:0 = combine(#2,#300)
H342: r1:0 = combine(#200,#3)
H343: r1:0 = #-129
H344: r1:0 = ##5
H345: r0 = memw(r1)
H346: deallocframe
H347: allocframe(#16)
H348: if (p0) dealloc_return
H349: p0 = cmp.eq(r1,#-1) \; if (p0.new) jump:nt H349
H350: r20 = #22 \; jump H350
H351: if (p1) jump ##H351
H352: r0 = add(pc,#5)
