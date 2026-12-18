#include <lean/lean.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* Lean runtime & module initializers */
extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_integration_Integration_FFI_OrderGatewayFFI(uint8_t builtin);
extern lean_object *initialize_integration_Integration_FFI_GenericPipelineFFI(uint8_t builtin);

/* Exported Lean functions from Integration/FFI/GenericPipelineFFI.lean */
extern lean_object *lean_pipeline_list_json(uint8_t dummy);
extern lean_object *lean_pipeline_manifest_json(lean_object *pid);
extern lean_object *lean_pipeline_new(lean_object *pid);
extern lean_object *lean_pipeline_step_json(lean_object *lp, lean_object *input_json);
extern lean_object *lean_pipeline_deliver(lean_object *lp, uint64_t idx);
extern lean_object *lean_pipeline_drain(lean_object *lp);
extern uint64_t lean_pipeline_inflight(lean_object *lp);
extern uint64_t lean_pipeline_weight(lean_object *lp, uint64_t target_id);

/* Exported Lean functions from Integration/FFI/OrderGatewayFFI.lean */
extern lean_object *lean_gateway_init(lean_object *unit);
extern lean_object *lean_gateway_submit_order(
    lean_object *state,
    uint64_t order_id,
    lean_object *customer_id,
    lean_object *item,
    uint64_t amount_cents,
    uint8_t risk_code);
extern lean_object *lean_gateway_deliver(lean_object *state, uint64_t idx);
extern uint64_t lean_gateway_inflight_count(lean_object *state);
extern uint64_t lean_gateway_state_weight(lean_object *state, uint64_t target_order_id);

static int g_runtime_initialized = 0;

int gateway_runtime_init(void) {
    if (g_runtime_initialized) {
        return 0;
    }
    lean_initialize_runtime_module();
    lean_object *res = initialize_integration_Integration_FFI_OrderGatewayFFI(1);
    if (lean_io_result_is_ok(res)) {
        lean_dec_ref(res);
    } else {
        lean_io_result_show_error(res);
        lean_dec(res);
        return -1;
    }
    lean_object *res2 = initialize_integration_Integration_FFI_GenericPipelineFFI(1);
    if (lean_io_result_is_ok(res2)) {
        lean_dec_ref(res2);
    } else {
        lean_io_result_show_error(res2);
        lean_dec(res2);
        return -1;
    }
    lean_io_mark_end_initialization();
    g_runtime_initialized = 1;
    return 0;
}

void *gateway_new(void) {
    lean_object *state = lean_gateway_init(lean_box(0));
    return (void *)state;
}

void gateway_free(void *handle) {
    if (handle != NULL) {
        lean_dec((lean_object *)handle);
    }
}

static char *copy_lean_string(lean_object *str_obj) {
    const char *cstr = lean_string_cstr(str_obj);
    size_t len = strlen(cstr);
    char *copy = (char *)malloc(len + 1);
    if (copy != NULL) {
        memcpy(copy, cstr, len + 1);
    }
    return copy;
}

char *gateway_submit_order(
    void **handle_ptr,
    uint64_t order_id,
    const char *customer_id,
    const char *item,
    uint64_t amount_cents,
    uint8_t risk_code) {
    if (handle_ptr == NULL || *handle_ptr == NULL) {
        return NULL;
    }
    lean_object *state = (lean_object *)(*handle_ptr);
    lean_object *cust_obj = lean_mk_string(customer_id != NULL ? customer_id : "");
    lean_object *item_obj = lean_mk_string(item != NULL ? item : "");

    /* lean_gateway_submit_order consumes owned state, cust_obj, item_obj */
    lean_object *pair = lean_gateway_submit_order(
        state, order_id, cust_obj, item_obj, amount_cents, risk_code);

    lean_object *new_state = lean_ctor_get(pair, 0);
    lean_object *out_str = lean_ctor_get(pair, 1);

    lean_inc(new_state);
    char *result = copy_lean_string(out_str);
    lean_dec(pair);

    *handle_ptr = (void *)new_state;
    return result;
}

char *gateway_deliver(void **handle_ptr, uint64_t idx) {
    if (handle_ptr == NULL || *handle_ptr == NULL) {
        return NULL;
    }
    lean_object *state = (lean_object *)(*handle_ptr);

    /* lean_gateway_deliver consumes owned state */
    lean_object *pair = lean_gateway_deliver(state, idx);

    lean_object *new_state = lean_ctor_get(pair, 0);
    lean_object *out_str = lean_ctor_get(pair, 1);

    lean_inc(new_state);
    char *result = copy_lean_string(out_str);
    lean_dec(pair);

    *handle_ptr = (void *)new_state;
    return result;
}

uint64_t gateway_inflight_count(void *handle) {
    if (handle == NULL) {
        return 0;
    }
    lean_object *state = (lean_object *)handle;
    lean_inc(state);
    return lean_gateway_inflight_count(state);
}

uint64_t gateway_state_weight(void *handle, uint64_t target_order_id) {
    if (handle == NULL) {
        return 0;
    }
    lean_object *state = (lean_object *)handle;
    lean_inc(state);
    return lean_gateway_state_weight(state, target_order_id);
}

void gateway_free_string(char *s) {
    if (s != NULL) {
        free(s);
    }
}

/* ===== Universal Single-Source Generic Pipeline ABI ===== */

char *pipeline_list_json(void) {
    lean_object *s = lean_pipeline_list_json(0);
    char *copy = copy_lean_string(s);
    lean_dec(s);
    return copy;
}

char *pipeline_manifest_json(const char *pipeline_id) {
    lean_object *pid = lean_mk_string(pipeline_id != NULL ? pipeline_id : "");
    lean_object *s = lean_pipeline_manifest_json(pid);
    char *copy = copy_lean_string(s);
    lean_dec(s);
    return copy;
}

void *pipeline_new(const char *pipeline_id) {
    lean_object *pid = lean_mk_string(pipeline_id != NULL ? pipeline_id : "");
    return (void *)lean_pipeline_new(pid);
}

void pipeline_free(void *handle) {
    if (handle != NULL) {
        lean_dec((lean_object *)handle);
    }
}

char *pipeline_step_json(void **handle_ptr, const char *input_json) {
    if (handle_ptr == NULL || *handle_ptr == NULL) {
        return NULL;
    }
    lean_object *lp = (lean_object *)(*handle_ptr);
    lean_object *inp = lean_mk_string(input_json != NULL ? input_json : "{}");
    lean_object *pair = lean_pipeline_step_json(lp, inp);
    lean_object *new_lp = lean_ctor_get(pair, 0);
    lean_object *out_str = lean_ctor_get(pair, 1);
    lean_inc(new_lp);
    char *result = copy_lean_string(out_str);
    lean_dec(pair);
    *handle_ptr = (void *)new_lp;
    return result;
}

char *pipeline_deliver(void **handle_ptr, uint64_t idx) {
    if (handle_ptr == NULL || *handle_ptr == NULL) {
        return NULL;
    }
    lean_object *lp = (lean_object *)(*handle_ptr);
    lean_object *pair = lean_pipeline_deliver(lp, idx);
    lean_object *new_lp = lean_ctor_get(pair, 0);
    lean_object *out_str = lean_ctor_get(pair, 1);
    lean_inc(new_lp);
    char *result = copy_lean_string(out_str);
    lean_dec(pair);
    *handle_ptr = (void *)new_lp;
    return result;
}

char *pipeline_drain(void **handle_ptr) {
    if (handle_ptr == NULL || *handle_ptr == NULL) {
        return NULL;
    }
    lean_object *lp = (lean_object *)(*handle_ptr);
    lean_object *pair = lean_pipeline_drain(lp);
    lean_object *new_lp = lean_ctor_get(pair, 0);
    lean_object *out_str = lean_ctor_get(pair, 1);
    lean_inc(new_lp);
    char *result = copy_lean_string(out_str);
    lean_dec(pair);
    *handle_ptr = (void *)new_lp;
    return result;
}

uint64_t pipeline_inflight(void *handle) {
    if (handle == NULL) {
        return 0;
    }
    lean_object *lp = (lean_object *)handle;
    lean_inc(lp);
    return lean_pipeline_inflight(lp);
}

uint64_t pipeline_weight(void *handle, uint64_t target_id) {
    if (handle == NULL) {
        return 0;
    }
    lean_object *lp = (lean_object *)handle;
    lean_inc(lp);
    return lean_pipeline_weight(lp, target_id);
}
